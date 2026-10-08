/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Computability.Automata.NA.Basic
public import LeanNbadet.Automata.Dpa
public import LeanNbadet.Determinize.Normalize
public import LeanNbadet.Determinize.PruneFacts
public import LeanNbadet.Determinize.ComponentOf

/-!
# Executable mirror of the construction pipeline

The proved pipeline (`step` → `prune` → `mergeSlice` → `normalize`,
`Pipeline.lean` / `MergeTheory.lean` / `Normalize.lean`) is stated over
`Set Q` — a `Set` is an opaque predicate, so the pipeline's
`[dec : ∀ s : Set Q, Decidable s.Nonempty]` argument can never be a
computable function, and `#eval`/`native_decide` cannot run it.

This module is the **executable refinement**: the SAME algorithm over
`Finset Q`, where every operation (successor image, set difference,
nonemptiness, minimum) is computable.  The rank bookkeeping (hold/trailing
consolidation, green/red, the dominating rank, the dense rerank) is copied
verbatim from the abstract definitions — it is representation-independent.

`#eval` demos at the bottom run the thesis's worked example (described in
`Examples.lean`) through the transitions.

The bridge theorems connecting `stepE`/`pruneE`/… to the abstract
`step`/`prune`/… are the `*_bridge` lemmas in this file, culminating in
`transition_bridge` (identity) and `transition_bridge_gen` (general
`EMergeSpec`, with the executable max-collapse strategy and
`determinizeG`).  Language correctness of the packaged automata lives in
`Correctness/Packaging.lean` (`determinizeE_accepts`, `determinizeG_accepts`,
`determinizeSafra_accepts`).

The general merge interface (`EMergeSpec`/`EMergeStrategy`) has three
computable instances: identity, max-collapse (`bannedAt`/`maxCollapseGrp`),
and Safra (`safraStartE`/`safraCutE`/`safraGrpFunE`/`safraEMergeSpec`, with
`ex_safra_grp`/`ex_safra_merge` checking the grouping on the worked
example).  Their `StrategyCorr` proofs live in `Packaging.lean`.
-/

@[expose] public section

namespace LeanNbadet.Determinize.Exec

open Set Cslib Automata

variable {Q : Type*} {Symbol : Type*}

/-! ## Finite-data mirror types -/

/-- Executable pre-slice entry: a finite set + tentative rank. -/
structure EEntry (Q : Type*) where
  /-- The finite set at this position. -/
  s : Finset Q
  /-- Its tentative rank before pruning. -/
  r : ℕ
deriving DecidableEq

/-- Executable pre-slice. -/
abbrev ESlice (Q : Type*) := List (EEntry Q)

/-- Executable component (no proof fields needed for execution). -/
structure EComponent (Q : Type*) (poolSize : ℕ) where
  /-- Tuple length. -/
  arity : ℕ
  /-- The ordered tuple of finite sets. -/
  sets : Fin arity → Finset Q
  /-- The ranking into the shared pool. -/
  rank : Fin arity → Fin poolSize

/-! ## `step` mirror (det:389–400), with an explicit image function -/

/-- Successor image of a finite set under `x` (the mirror of
    `nba.setImage`), parametrized by the explicit transition image `δ`. -/
def imageE [DecidableEq Q] (δ : Q → Symbol → Finset Q) (S : Finset Q)
    (x : Symbol) : Finset Q :=
  S.biUnion (fun q => δ q x)

/-- Union of the sets strictly left of `i` (mirror of `leftUnion`). -/
def leftUnionE [DecidableEq Q] {poolSize : ℕ}
    (c : EComponent Q poolSize) (i : Fin c.arity) : Finset Q :=
  (Finset.univ.filter (fun j : Fin c.arity => (j : ℕ) < (i : ℕ))).biUnion c.sets

/-- Reduced successors (mirror of `reducedSucc`, det:391). -/
def reducedSuccE [DecidableEq Q] (δ : Q → Symbol → Finset Q)
    {poolSize : ℕ} (c : EComponent Q poolSize) (i : Fin c.arity)
    (x : Symbol) : Finset Q :=
  imageE δ (c.sets i) x \ imageE δ (leftUnionE c i) x

/-- Left child (accepting reduced successors). -/
def leftChildE [DecidableEq Q] (δ : Q → Symbol → Finset Q)
    (F : Finset Q) {poolSize : ℕ} (c : EComponent Q poolSize)
    (i : Fin c.arity) (x : Symbol) : Finset Q :=
  reducedSuccE δ c i x ∩ F

/-- Right child (non-accepting reduced successors). -/
def rightChildE [DecidableEq Q] (δ : Q → Symbol → Finset Q)
    (F : Finset Q) {poolSize : ℕ} (c : EComponent Q poolSize)
    (i : Fin c.arity) (x : Symbol) : Finset Q :=
  reducedSuccE δ c i x \ F

/-- `stepE`: mirror of `step` (D6 fresh ranks `poolSize + n`). -/
def stepE [DecidableEq Q] (δ : Q → Symbol → Finset Q)
    (F : Finset Q) {poolSize : ℕ} (c : EComponent Q poolSize)
    (x : Symbol) : ESlice Q :=
  (List.range c.arity).flatMap fun n =>
    if hn : n < c.arity then
      let i : Fin c.arity := ⟨n, hn⟩
      [ ⟨leftChildE δ F c i x, poolSize + n⟩,
        ⟨rightChildE δ F c i x, (c.rank i : ℕ)⟩ ]
    else []

/-! ## `prune` mirror (det:402–429) -/

/-- Walk result mirror (same bookkeeping as `PruneWalkResult`). -/
structure PruneWalkResultE (Q : Type*) where
  /-- Surviving entries with consolidated ranks, in reverse order. -/
  sliceRev : List (EEntry Q)
  /-- Ranks seen at empty positions. -/
  ranksAtEmpty : List ℕ
  /-- Every rank occurring in the input. -/
  imgAlphaHat  : List ℕ

/-- `pruneWalkE`: the hold/trailing walk, verbatim from `pruneWalk` with
    `Finset.Nonempty` in place of the abstract nonemptiness test. -/
def pruneWalkE (ps : ESlice Q) (held : Option (EEntry Q)) (trailing : List ℕ)
    (acc : PruneWalkResultE Q) : PruneWalkResultE Q :=
  match ps with
  | [] =>
    match held with
    | none => acc
    | some e =>
      let newRank := (e.r :: trailing).minD e.r
      { acc with sliceRev := ⟨e.s, newRank⟩ :: acc.sliceRev }
  | e :: rest =>
    if e.s.Nonempty then
      match held with
      | none =>
        pruneWalkE rest (some e) []
          { acc with imgAlphaHat := e.r :: acc.imgAlphaHat }
      | some h =>
        let newRank := (h.r :: trailing).minD h.r
        pruneWalkE rest (some e) []
          { acc with sliceRev    := ⟨h.s, newRank⟩ :: acc.sliceRev,
                      imgAlphaHat := e.r :: acc.imgAlphaHat }
    else
      pruneWalkE rest held (e.r :: trailing)
        { acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                    imgAlphaHat  := e.r :: acc.imgAlphaHat }

/-- Prune result mirror (same fields as `PruneResult`). -/
structure PruneResultE (Q : Type*) where
  /-- The consolidated slice. -/
  slice : ESlice Q
  /-- Green ranks. -/
  green    : List ℕ
  /-- Red ranks. -/
  red      : List ℕ
  /-- The dominating rank. -/
  domRank  : ℕ
  /-- The emitted priority. -/
  priority : ℕ

/-- `pruneE`: mirror of `prune` (same signal computation — the original
    uses the same `List.minD`, so the arithmetic is identical). -/
def pruneE [Fintype Q] (ps : ESlice Q) : PruneResultE Q :=
  let w := pruneWalkE ps none [] ⟨[], [], []⟩
  let slice := w.sliceRev.reverse
  let imgAlphaTilde := slice.map (·.r)
  let G := imgAlphaTilde.filter (· ∈ w.ranksAtEmpty)
  let R := w.imgAlphaHat.filter (· ∉ imgAlphaTilde)
  let A := G ++ R
  let k := List.minD (2 * Fintype.card Q + 1) A
  let prio := if A = [] then 2 * (w.imgAlphaHat.foldl max 0 + 1) + 1
              else if k ∈ G then 2 * k else 2 * max 1 k - 1
  ⟨slice, G, R, k, prio⟩

/-! ## `merge` (identity instance) and `normalize` (verbatim) -/

/-- Identity merge (mirror of `mergeSlice` at the identity spec).  The
    general `MergeSpec` mirror lands with its bridge; the identity instance
    is what the basic Muller–Schupp construction uses. -/
def mergeSliceE (ps : ESlice Q) : ESlice Q := ps

/-- `normalizeE`: verbatim copy of the tree-preserving dense rerank
    (det:434–443) — pure rank arithmetic, representation-independent. -/
def normalizeE (ps : ESlice Q) : ESlice Q :=
  ps.mapIdx fun i e =>
    ⟨e.s, (ps.filter (fun e' => e'.r < e.r)).length
            + ((ps.take i).filter (fun e' => e'.r = e.r)).length⟩

/-- One full executable transition: `stepE → pruneE → mergeSliceE →
    normalizeE`, returning the normalized slice plus the priority. -/
def transitionE [Fintype Q] [DecidableEq Q] (δ : Q → Symbol → Finset Q)
    (F : Finset Q) {poolSize : ℕ} (c : EComponent Q poolSize)
    (x : Symbol) : ESlice Q × ℕ :=
  let pr := pruneE (stepE δ F c x)
  (normalizeE (mergeSliceE pr.slice), pr.priority)

/-! ## The thesis's worked example (concrete_example_det.tex), executable

States `q₀…q₅` as `0…5`; `F = {q₂, q₃, q₅} = {2, 3, 5}`; the x-transition
relation is `q₀↦q₀, q₁↦q₁, q₂↦{q₁,q₂}, q₃↦q₃, q₄↦q₄, q₅↦q₅`. -/

/-- The example's successor image `δ`. -/
def exδ (q : Fin 6) (_ : Unit) : Finset (Fin 6) :=
  match q with
  | 0 => {0}
  | 1 => {1}
  | 2 => {1, 2}
  | 3 => {3}
  | 4 => {4}
  | 5 => {5}

/-- Accepting states `F = {q₂, q₃, q₅}`. -/
def exF : Finset (Fin 6) := {2, 3, 5}

/-- The starting macro-state, ranks in the thesis's 1-based convention
    (0-based here: `({q₂}³, {q₃}⁵, {q₁}², {q₅}⁶, {q₄}⁴, {q₀}¹)` ↦ ranks
    `2, 4, 1, 5, 3, 0`). -/
def exInit : EComponent (Fin 6) 6 :=
  { arity := 6
  , sets := fun i => match i with
      | 0 => {2} | 1 => {3} | 2 => {1}
      | 3 => {5} | 4 => {4} | 5 => {0}
  , rank := fun i => match i with
      | 0 => 2 | 1 => 4 | 2 => 1
      | 3 => 5 | 4 => 3 | 5 => 0 }

-- Print the step slice (mirror of the thesis's pre-slice table).

-- Print the pruned slice and the signals (thesis: k = 2, priority = 4).

-- Print the normalized component slot sets and dense ranks.

-- Print the emitted priority of the example transition.

/-! ## Machine-checked validation on the thesis example

The expected values below are read off the thesis trace
(`concrete_example_det.tex`, reproduced in `Examples.lean`), adjusted for
the two documented conventions: 0-based ranks (thesis minus 1) and D6
distinct fresh left-child ranks.  The ties to the thesis: the SET sequence
is verbatim; the consolidated ranks are the thesis's minus 1; the
normalized component (sets and dense ranks) is verbatim (dense ranks are
already 0-based); the priority is `2·domRank` (parity preserved). -/

/-- `step` produces exactly the thesis pre-slice's SET sequence; the ranks
    are the D6 fresh/inherited values in the 0-based convention. -/
theorem ex_step :
    (stepE exδ exF exInit ()).map (fun e => (e.s, e.r)) =
      [({2}, 6), ({1}, 2), ({3}, 7), (∅, 4), (∅, 8), (∅, 1),
       ({5}, 9), (∅, 5), (∅, 10), ({4}, 3), (∅, 11), ({0}, 0)] := by
  decide

/-- `prune` reproduces the thesis's consolidated slice (ranks minus 1),
    with `G = {1, 5}`, `R = {11, 10, 9, 8, 4, 7}` (0-based) — the thesis's
    `G = {2, 6, 7}`, `R = {5}` shifted, where the fresh rank 6 (thesis 7)
    is green because it marked empty positions and survived. -/
theorem ex_prune :
    (pruneE (stepE exδ exF exInit ())).slice.map (fun e => (e.s, e.r)) =
      [({2}, 6), ({1}, 2), ({3}, 1), ({5}, 5), ({4}, 3), ({0}, 0)] ∧
    (pruneE (stepE exδ exF exInit ())).green = [1, 5] ∧
    (pruneE (stepE exδ exF exInit ())).red = [11, 10, 9, 8, 4, 7] ∧
    (pruneE (stepE exδ exF exInit ())).domRank = 1 ∧
    (pruneE (stepE exδ exF exInit ())).priority = 2 := by
  decide

/-- The full transition reproduces the thesis's final normalized component
    (sets AND dense ranks verbatim: `({q₂}⁵, {q₁}², {q₃}¹, {q₅}⁴, {q₄}³,
    {q₀}⁰)`), emitting priority `2 = 2·1` (thesis `4 = 2·2`). -/
theorem ex_transition :
    (transitionE exδ exF exInit ()).1.map (fun e => (e.s, e.r)) =
      [({2}, 5), ({1}, 2), ({3}, 1), ({5}, 4), ({4}, 3), ({0}, 0)] ∧
    (transitionE exδ exF exInit ()).2 = 2 := by
  decide

/-! ## The bridge to the abstract pipeline

We prove, stage by stage, that the executable mirror computes the same
object as the abstract `Set`-based definitions.  The connector is the
entry coercion `toPre : EEntry Q → PreEntry Q` (the set as a `Set` via
`Finset` coercion, rank unchanged). -/

/-- Entry coercion: an executable entry is the abstract entry with its
    `Finset` coerced to a `Set`. -/
def toPre (e : EEntry Q) : PreEntry Q := ⟨↑e.s, e.r⟩

/-- The rank filter counts are preserved by the coercion. -/
lemma filter_length_map_toPre (l : ESlice Q) (P : ℕ → Prop) [DecidablePred P] :
    ((l.map toPre).filter (fun e : PreEntry Q => P e.r)).length
      = (l.filter (fun e : EEntry Q => P e.r)).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have h1 : decide (P (toPre a).r) = decide (P a.r) := rfl
    simp only [List.map_cons, List.filter_cons, h1]
    by_cases h : P a.r <;> simp [h, ih]

/-- The rank filter counts are preserved by the coercion. -/
lemma filter_lt_length_map_toPre (l : ESlice Q) (r : ℕ) :
    ((l.map toPre).filter (fun e : PreEntry Q => e.r < r)).length
      = (l.filter (fun e : EEntry Q => e.r < r)).length :=
  filter_length_map_toPre l (fun r' => r' < r)

/-- The tie-break filter counts are preserved by the coercion. -/
lemma filter_eq_length_map_toPre (l : ESlice Q) (r : ℕ) :
    ((l.map toPre).filter (fun e : PreEntry Q => e.r = r)).length
      = (l.filter (fun e : EEntry Q => e.r = r)).length :=
  filter_length_map_toPre l (fun r' => r' = r)

/-- `mapIdx` commutes with the entry coercion (for arbitrary index-shifted
    rank functions satisfying the coercion compatibility). -/
lemma mapIdx_map_toPre : ∀ (l : ESlice Q)
    (fE : ℕ → EEntry Q → EEntry Q) (f : ℕ → PreEntry Q → PreEntry Q),
    (∀ i e, toPre (fE i e) = f i (toPre e)) →
    (l.mapIdx fE).map toPre = (l.map toPre).mapIdx f := by
  intro l
  induction l with
  | nil => intro _ _ _; rfl
  | cons a t ih =>
    intro fE f h
    simp only [List.mapIdx_cons, List.map_cons]
    rw [ih (fun i e => fE (i + 1) e) (fun i e => f (i + 1) e)
      (fun i e => h (i + 1) e), h 0 a]

/-- **Bridge (stage 1): `normalizeE` computes `normalize`.**  The dense
    rerank is pure rank arithmetic, so the mirror is exact. -/
theorem normalize_bridge (ps : ESlice Q) :
    (normalizeE ps).map toPre = normalize (ps.map toPre) := by
  have h := mapIdx_map_toPre ps
    (fun i (e : EEntry Q) => ⟨e.s, (ps.filter (fun e' : EEntry Q => e'.r < e.r)).length
      + ((ps.take i).filter (fun e' : EEntry Q => e'.r = e.r)).length⟩)
    (fun i (e : PreEntry Q) =>
      ⟨e.s, ((ps.map toPre).filter (fun e' : PreEntry Q => e'.r < e.r)).length
        + (((ps.map toPre).take i).filter (fun e' : PreEntry Q => e'.r = e.r)).length⟩)
    (by
      intro i e
      apply congrArg₂ (fun (s : Set Q) (r : ℕ) => (⟨s, r⟩ : PreEntry Q))
      · rfl
      · change (ps.filter (fun e' : EEntry Q => e'.r < e.r)).length
            + ((ps.take i).filter (fun e' : EEntry Q => e'.r = e.r)).length
          = ((ps.map toPre).filter (fun e' : PreEntry Q => e'.r < e.r)).length
            + (((ps.map toPre).take i).filter (fun e' : PreEntry Q => e'.r = e.r)).length
        rw [← List.map_take, filter_lt_length_map_toPre ps e.r,
          filter_eq_length_map_toPre (ps.take i) e.r])
  simpa only [normalizeE, normalize] using h

/-! ## Bridge (stage 2, part 1): the successor image

The transition-image correspondence: if `δ` implements the NBA's relation
(`q' ∈ δ q x ↔ nba.Tr q x q'`), then `imageE` implements `setImage`. -/

/-- `imageE` computes the abstract successor image under the relation
    correspondence. -/
lemma coe_imageE [DecidableEq Q] {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (S : Finset Q) (x : Symbol) :
    ↑(imageE δ S x) = nba.setImage (↑S) x := by
  ext q'
  simp only [imageE, Finset.mem_coe, Finset.mem_biUnion, LTS.mem_setImage]
  exact ⟨fun ⟨q, hq, hq'⟩ => ⟨q, hq, (hδ q x q').mp hq'⟩,
         fun ⟨q, hq, hq'⟩ => ⟨q, hq, (hδ q x q').mpr hq'⟩⟩

/-! ## Bridge (stage 2, part 2): left-union and reduced successors -/

/-- **Component correspondence** packaging: same arity (as a hypothesis),
    position-wise set correspondence, and position-wise rank agreement. -/
structure ComponentCorr {poolSize poolSizeE : ℕ} (c : Component Q poolSize)
    (cE : EComponent Q poolSizeE) : Prop where
  arity_eq : c.arity = cE.arity
  sets_eq : ∀ (j : ℕ) (hj : j < c.arity) (hjE : j < cE.arity),
    ↑(cE.sets ⟨j, hjE⟩) = c.sets ⟨j, hj⟩
  rank_eq : ∀ (j : ℕ) (hj : j < c.arity) (hjE : j < cE.arity),
    ((cE.rank ⟨j, hjE⟩ : ℕ) = (c.rank ⟨j, hj⟩ : ℕ))

/-- `leftUnionE` computes `leftUnion` (the Finset-filter biUnion is the
    finite enumeration of the abstract subtype-indexed iUnion). -/
lemma coe_leftUnionE [DecidableEq Q] {poolSize : ℕ}
    {poolSizeE : ℕ} (c : Component Q poolSize) (cE : EComponent Q poolSizeE)
    (h : ComponentCorr c cE) (i : Fin cE.arity) :
    ↑(leftUnionE cE i) = leftUnion c (Fin.cast h.arity_eq.symm i) := by
  ext q
  simp only [leftUnionE, leftUnion, Finset.mem_coe, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iUnion]
  constructor
  · rintro ⟨j, hjlt, hq⟩
    refine ⟨⟨⟨(j : ℕ), by have har := h.arity_eq; have := j.isLt; omega⟩, ?_⟩, ?_⟩
    · change (j : ℕ) < (Fin.cast h.arity_eq.symm i : ℕ)
      rw [Fin.val_cast]; exact hjlt
    · have hcoe := h.sets_eq (j : ℕ)
        (by have har := h.arity_eq; have := j.isLt; omega) j.isLt
      rw [← hcoe]; exact hq
  · rintro ⟨⟨j, hjlt⟩, hq⟩
    refine ⟨⟨(j : ℕ), by have har := h.arity_eq; have := j.isLt; omega⟩, ?_, ?_⟩
    · change (j : ℕ) < (i : ℕ)
      have := hjlt
      rw [Fin.val_cast] at this
      exact this
    · have hcoe := h.sets_eq (j : ℕ) j.isLt
        (by have har := h.arity_eq; have := j.isLt; omega)
      rw [← Finset.mem_coe, hcoe]; exact hq

/-- `reducedSuccE` computes `reducedSucc` (image of the set minus image of
    the left union, both transported). -/
lemma coe_reducedSuccE [DecidableEq Q] {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    {poolSize poolSizeE : ℕ} (c : Component Q poolSize) (cE : EComponent Q poolSizeE)
    (h : ComponentCorr c cE) (i : Fin cE.arity) (x : Symbol) :
    ↑(reducedSuccE δ cE i x) = reducedSucc nba c (Fin.cast h.arity_eq.symm i) x := by
  unfold reducedSuccE reducedSucc
  rw [Finset.coe_sdiff, coe_imageE δ hδ (cE.sets i) x,
    coe_imageE δ hδ (leftUnionE cE i) x, coe_leftUnionE c cE h i,
    h.sets_eq (i : ℕ)
      (by have har := h.arity_eq; have := i.isLt; omega) i.isLt]
  all_goals rfl

/-- `leftChildE` computes `leftChild` (under the accept-set correspondence
    `↑F = nba.accept`). -/
lemma coe_leftChildE [DecidableEq Q] {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    {poolSize poolSizeE : ℕ} (c : Component Q poolSize) (cE : EComponent Q poolSizeE)
    (h : ComponentCorr c cE) (i : Fin cE.arity) (x : Symbol) :
    ↑(leftChildE δ F cE i x) = leftChild nba c (Fin.cast h.arity_eq.symm i) x := by
  unfold leftChildE leftChild
  rw [Finset.coe_inter, coe_reducedSuccE δ hδ c cE h i x, hF]

/-- `rightChildE` computes `rightChild`. -/
lemma coe_rightChildE [DecidableEq Q] {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    {poolSize poolSizeE : ℕ} (c : Component Q poolSize) (cE : EComponent Q poolSizeE)
    (h : ComponentCorr c cE) (i : Fin cE.arity) (x : Symbol) :
    ↑(rightChildE δ F cE i x) = rightChild nba c (Fin.cast h.arity_eq.symm i) x := by
  unfold rightChildE rightChild
  rw [Finset.coe_sdiff, coe_reducedSuccE δ hδ c cE h i x, hF]

/-- **Bridge (stage 2, `step`): `stepE` computes `step`.**  The flatMap over
    the arity ranges corresponds pointwise: the left/right children transport
    by `coe_leftChildE`/`coe_rightChildE`, the fresh ranks agree
    syntactically, the inherited ranks by `ComponentCorr.rank_eq`. -/
theorem step_bridge [DecidableEq Q] {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    {poolSize poolSizeE : ℕ} (c : Component Q poolSize) (cE : EComponent Q poolSizeE)
    (h : ComponentCorr c cE) (hpool : poolSize = poolSizeE) (x : Symbol) :
    (stepE δ F cE x).map toPre = step nba c x := by
  unfold stepE step
  rw [List.map_flatMap, show List.range cE.arity = List.range c.arity from by rw [h.arity_eq]]
  refine List.flatMap_congr (fun n hn => ?_)
  have hnC : n < c.arity := List.mem_range.mp hn
  have hnE : n < cE.arity := by have har := h.arity_eq; omega
  rw [dite_eq_left hnE, dite_eq_left hnC]
  simp only [List.map_cons, List.map_nil]
  have e1 : toPre ⟨leftChildE δ F cE ⟨n, hnE⟩ x, poolSizeE + n⟩ =
      (⟨leftChild nba c ⟨n, hnC⟩ x, poolSize + n⟩ : PreEntry Q) := by
    apply congrArg₂ (fun (s : Set Q) (r : ℕ) => (⟨s, r⟩ : PreEntry Q))
    · exact coe_leftChildE δ hδ F hF c cE h ⟨n, hnE⟩ x
    · rw [hpool]
  have e2 : toPre ⟨rightChildE δ F cE ⟨n, hnE⟩ x,
      (cE.rank ⟨n, hnE⟩ : ℕ)⟩ =
      (⟨rightChild nba c ⟨n, hnC⟩ x, (c.rank ⟨n, hnC⟩ : ℕ)⟩ : PreEntry Q) := by
    apply congrArg₂ (fun (s : Set Q) (r : ℕ) => (⟨s, r⟩ : PreEntry Q))
    · exact coe_rightChildE δ hδ F hF c cE h ⟨n, hnE⟩ x
    · exact h.rank_eq n hnC hnE
  rw [e1, e2]

/-! ## Bridge (stage 3): the prune walk and prune

The decision-case-split: the abstract walk tests `Set.Nonempty` on a
coerced set, the executable walk tests `Finset.Nonempty`; they agree by
`Finset.coe_nonempty`. -/

/-- Coercion of the walk accumulator. -/
def toResult (acc : PruneWalkResultE Q) : PruneWalkResult Q :=
  { sliceRev := acc.sliceRev.map toPre
  , ranksAtEmpty := acc.ranksAtEmpty
  , imgAlphaHat := acc.imgAlphaHat }

/-- **Bridge (stage 3, walk): `pruneWalkE` computes `pruneWalk`**, for ANY
    abstract decidability instance (every `Decidable` value decides its
    proposition correctly, so the branch choices agree). -/
theorem pruneWalk_bridge (dec : ∀ s : Set Q, Decidable s.Nonempty) :
    ∀ (ps : ESlice Q) (held : Option (EEntry Q)) (trailing : List ℕ)
      (acc : PruneWalkResultE Q),
    toResult (pruneWalkE ps held trailing acc) =
      pruneWalk (ps.map toPre) (held.map toPre) trailing (toResult acc)
        (dec := dec) := by
  intro ps
  induction ps with
  | nil =>
    intro held trailing acc
    cases held with
    | none => rfl
    | some e => rfl
  | cons e rest ih =>
    intro held trailing acc
    rw [pruneWalkE.eq_def, pruneWalk.eq_def]
    simp only [List.map_cons]
    cases held with
    | none =>
      by_cases hne : e.s.Nonempty
      · have hne' : (toPre e).s.Nonempty := Finset.coe_nonempty.mpr hne
        rw [ite_eq_left hne, ite_eq_left hne']
        exact ih (some e) [] _
      · have hne' : ¬ (toPre e).s.Nonempty := fun h => hne (Finset.coe_nonempty.mp h)
        rw [ite_eq_right hne, ite_eq_right hne']
        exact ih none (e.r :: trailing) _
    | some h =>
      by_cases hne : e.s.Nonempty
      · have hne' : (toPre e).s.Nonempty := Finset.coe_nonempty.mpr hne
        rw [ite_eq_left hne, ite_eq_left hne']
        exact ih (some e) [] _
      · have hne' : ¬ (toPre e).s.Nonempty := fun h => hne (Finset.coe_nonempty.mp h)
        rw [ite_eq_right hne, ite_eq_right hne']
        exact ih (some h) (e.r :: trailing) _

/-- Coercion of the prune result. -/
def toPruneResult (r : PruneResultE Q) : PruneResult Q :=
  { slice := r.slice.map toPre, green := {n : ℕ | n ∈ r.green}
  , red := {n : ℕ | n ∈ r.red}
  , domRank := r.domRank, priority := r.priority }

/-- Mapping `toPre` preserves the rank list. -/
lemma map_toPre_r (l : ESlice Q) : (l.map toPre).map (·.r) = l.map (·.r) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.cons.injEq, ih, and_true]; rfl

/-- **Bridge (stage 3, prune): `pruneE` computes `prune`.**  The walk
    bridge transfers to the walk-result projections; the signal arithmetic
    (green/red/`minD`/priority) is representation-independent. -/
theorem prune_bridge [Fintype Q]
    (dec : ∀ s : Set Q, Decidable s.Nonempty) (ps : ESlice Q) :
    toPruneResult (pruneE ps) = prune (ps.map toPre) (dec := dec) := by
  have hw := pruneWalk_bridge dec ps none [] ⟨[], [], []⟩
  have h1 : (pruneWalkE ps none [] (⟨[], [], []⟩ : PruneWalkResultE Q)).sliceRev.map toPre
      = (pruneWalk (ps.map toPre) none [] (⟨[], [], []⟩ : PruneWalkResult Q)
          (dec := dec)).sliceRev := by
    have := congrArg PruneWalkResult.sliceRev hw
    simpa only [toResult, Option.map_none, List.map_nil] using this
  have h2 : (pruneWalkE ps none [] (⟨[], [], []⟩ : PruneWalkResultE Q)).ranksAtEmpty
      = (pruneWalk (ps.map toPre) none [] (⟨[], [], []⟩ : PruneWalkResult Q)
          (dec := dec)).ranksAtEmpty := by
    have := congrArg PruneWalkResult.ranksAtEmpty hw
    simpa only [toResult, Option.map_none, List.map_nil] using this
  have h3 : (pruneWalkE ps none [] (⟨[], [], []⟩ : PruneWalkResultE Q)).imgAlphaHat
      = (pruneWalk (ps.map toPre) none [] (⟨[], [], []⟩ : PruneWalkResult Q)
          (dec := dec)).imgAlphaHat := by
    have := congrArg PruneWalkResult.imgAlphaHat hw
    simpa only [toResult, Option.map_none, List.map_nil] using this
  have h4 : (pruneWalkE ps none [] (⟨[], [], []⟩ : PruneWalkResultE Q)).sliceRev.reverse.map (·.r)
      = (pruneWalk (ps.map toPre) none [] (⟨[], [], []⟩ : PruneWalkResult Q)
          (dec := dec)).sliceRev.reverse.map (·.r) := by
    have h := congrArg (fun (l : List (PreEntry Q)) => l.map (·.r))
      (congrArg List.reverse h1)
    rw [List.map_reverse, map_toPre_r, ← List.map_reverse] at h
    exact h
  unfold pruneE prune toPruneResult
  dsimp only
  rw [List.map_reverse, h1, h4, h2, h3]

/-! ## Bridge (stage 4): merge (identity) and the full transition -/

/-- **Bridge (stage 4, merge): the identity mergeE computes the identity
    `mergeSlice`** (`mergeSlice_identity`). -/
theorem mergeSlice_bridge (ps : ESlice Q) (k : ℕ) (hne : 0 < ps.length) :
    (mergeSliceE ps).map toPre =
      mergeSlice (ps.map toPre)
        (identityMergeSpec (ps.map toPre) k (by rw [List.length_map]; exact hne)) := by
  rw [mergeSliceE]
  exact (mergeSlice_identity _).symm

/-! ## The executable general merge (`EMergeSpec`) -/

/-- Executable merge spec: the `Finset`-world mirror of `MergeSpec`. -/
structure EMergeSpec (ps : ESlice Q) (k : ℕ) where
  ps_ne : 0 < ps.length
  /-- The group index of each position (monotone, 0-based, gapless). -/
  grp : Fin ps.length → ℕ
  mono : ∀ (i j : Fin ps.length), (i : ℕ) ≤ j → grp i ≤ grp j
  start0 : grp ⟨0, ps_ne⟩ = 0
  noSkip : ∀ (i : Fin ps.length) (h : (i : ℕ) + 1 < ps.length),
      grp ⟨(i : ℕ) + 1, h⟩ ≤ grp i + 1
  lt_k_single : ∀ (l : Fin ps.length), (ps[l]'l.isLt).r < k →
      ∀ i : Fin ps.length, grp i = grp l → (i : ℕ) = (l : ℕ)
  eq_k_right : ∀ (l : Fin ps.length), (ps[l]'l.isLt).r = k →
      ∀ i : Fin ps.length, (l : ℕ) < i → grp i ≠ grp l

/-- The rank of the coerced entry is the entry's rank. -/
lemma get_map_toPre_r (ps : ESlice Q) (i : Fin (ps.map toPre).length) :
    ((ps.map toPre).get i).r
      = (ps.get (Fin.cast (by simp : (ps.map toPre).length = ps.length) i)).r := by
  simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
  rfl

/-- The set of the coerced entry is the entry's set. -/
lemma get_map_toPre_s (ps : ESlice Q) (i : Fin (ps.map toPre).length) :
    ((ps.map toPre).get i).s
      = ↑((ps.get (Fin.cast (by simp : (ps.map toPre).length = ps.length) i)).s : Finset Q) := by
  simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast, toPre]

namespace EMergeSpec

variable {ps : ESlice Q} {k : ℕ}

/-- The highest group label. -/
def grpMax (σ : EMergeSpec ps k) : ℕ :=
  σ.grp ⟨ps.length - 1, by have := σ.ps_ne; omega⟩

/-- Every label `≤ grpMax` is taken (`grp_surj_of`). -/
lemma grp_surj (σ : EMergeSpec ps k) :
    ∀ j ≤ σ.grpMax, ∃ i : Fin ps.length, σ.grp i = j :=
  grp_surj_of σ.ps_ne σ.grp σ.start0 σ.noSkip

/-- The executable spec as an abstract `MergeSpec` on the coerced slice. -/
def toMergeSpec (σ : EMergeSpec ps k) : MergeSpec (ps.map toPre) k where
  ps_ne := by
    simpa using σ.ps_ne
  grp := fun i => σ.grp (Fin.cast (by simp : (ps.map toPre).length = ps.length) i)
  mono := fun i j hij =>
    σ.mono (Fin.cast (by simp : (ps.map toPre).length = ps.length) i)
      (Fin.cast (by simp : (ps.map toPre).length = ps.length) j)
      (by simpa only [Fin.val_cast] using hij)
  start0 := by
    change σ.grp (Fin.cast (by simp : (ps.map toPre).length = ps.length)
      (⟨0, by simpa using σ.ps_ne⟩ : Fin (ps.map toPre).length)) = 0
    have h0 : Fin.cast (by simp : (ps.map toPre).length = ps.length)
        (⟨0, by simpa using σ.ps_ne⟩ : Fin (ps.map toPre).length)
          = (⟨0, σ.ps_ne⟩ : Fin ps.length) :=
      Fin.ext (by simp only [Fin.val_cast])
    rw [h0, σ.start0]
  noSkip := fun i h => by
    have h' : (i : ℕ) + 1 < ps.length :=
      lt_of_lt_of_eq h (List.length_map (as := ps) toPre)
    have hcast : (Fin.cast (by simp : (ps.map toPre).length = ps.length)
        (⟨(i : ℕ) + 1, h⟩ : Fin (ps.map toPre).length)) = (⟨(i : ℕ) + 1, h'⟩ : Fin ps.length) :=
      Fin.ext (by simp only [Fin.val_cast])
    have hcasti : (Fin.cast (by simp : (ps.map toPre).length = ps.length) i : Fin ps.length)
        = (⟨(i : ℕ), lt_of_lt_of_eq i.isLt (List.length_map (as := ps) toPre)⟩ : Fin ps.length) :=
      Fin.ext (by simp only [Fin.val_cast])
    change σ.grp (Fin.cast (by simp : (ps.map toPre).length = ps.length)
        (⟨(i : ℕ) + 1, h⟩ : Fin (ps.map toPre).length))
      ≤ σ.grp (Fin.cast (by simp : (ps.map toPre).length = ps.length) i) + 1
    rw [hcast, hcasti]
    exact σ.noSkip
      (⟨(i : ℕ), lt_of_lt_of_eq i.isLt (List.length_map (as := ps) toPre)⟩ : Fin ps.length) h'
  lt_k_single := fun l hl i hi => by
    have hl'' : (ps.get (Fin.cast (by simp : (ps.map toPre).length = ps.length) l)).r < k :=
      get_map_toPre_r ps l ▸ hl
    have hEq : σ.grp (Fin.cast (by simp : (ps.map toPre).length = ps.length) i)
        = σ.grp (Fin.cast (by simp : (ps.map toPre).length = ps.length) l) := hi
    have := σ.lt_k_single (Fin.cast (by simp : (ps.map toPre).length = ps.length) l) hl''
      (Fin.cast (by simp : (ps.map toPre).length = ps.length) i) hEq
    simpa only [Fin.val_cast] using this
  eq_k_right := fun l hl i hi => by
    have hl'' : (ps.get (Fin.cast (by simp : (ps.map toPre).length = ps.length) l)).r = k :=
      get_map_toPre_r ps l ▸ hl
    have hi' : (Fin.cast (by simp : (ps.map toPre).length = ps.length) l : ℕ)
        < Fin.cast (by simp : (ps.map toPre).length = ps.length) i := by
      simpa only [Fin.val_cast] using hi
    have := σ.eq_k_right (Fin.cast (by simp : (ps.map toPre).length = ps.length) l) hl''
      (Fin.cast (by simp : (ps.map toPre).length = ps.length) i) hi'
    simpa only [Fin.val_cast] using this

/-- The abstract `grpMax` of `toMergeSpec` is the executable `grpMax`. -/
lemma grpMax_toMergeSpec (σ : EMergeSpec ps k) :
    σ.toMergeSpec.grpMax = σ.grpMax := by
  simp only [MergeSpec.grpMax, grpMax, toMergeSpec]
  congr 1
  exact Fin.ext (by simp only [Fin.val_cast, List.length_map])

/-- The positions of a group (in the abstract index type, so the filtering
    condition is literally the abstract spec's `grp`). -/
def groupF (σ : EMergeSpec ps k) (j : Fin (σ.toMergeSpec.grpMax + 1)) :
    Finset (Fin (ps.map toPre).length) :=
  Finset.univ.filter (fun i : Fin (ps.map toPre).length => σ.toMergeSpec.grp i = (j : ℕ))

lemma groupF_nonempty (σ : EMergeSpec ps k) (j : Fin (σ.toMergeSpec.grpMax + 1)) :
    (groupF σ j).Nonempty := by
  have hle : (j : ℕ) ≤ σ.grpMax :=
    σ.grpMax_toMergeSpec ▸ Nat.lt_succ_iff.mp j.isLt
  obtain ⟨i, hi⟩ := σ.grp_surj (j : ℕ) hle
  refine ⟨Fin.cast (by simp : ps.length = (ps.map toPre).length) i, ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change σ.grp (Fin.cast (by simp : (ps.map toPre).length = ps.length)
    (Fin.cast (by simp : ps.length = (ps.map toPre).length) i)) = (j : ℕ)
  rw [show (Fin.cast (by simp : (ps.map toPre).length = ps.length)
      (Fin.cast (by simp : ps.length = (ps.map toPre).length) i)) = i from
    Fin.ext (by simp only [Fin.val_cast])]
  exact hi

lemma mem_groupF (σ : EMergeSpec ps k) (j : Fin (σ.toMergeSpec.grpMax + 1))
    (i : Fin (ps.map toPre).length) : i ∈ groupF σ j ↔ σ.toMergeSpec.grp i = (j : ℕ) := by
  simp only [groupF, Finset.mem_filter, Finset.mem_univ, true_and]

end EMergeSpec

open EMergeSpec

/-- The executable one-group entry (mirror of `mergedEntry`): union of the
    group members' sets and the minimum of their ranks. -/
def mergedEntryE [DecidableEq Q] (ps : ESlice Q) {k : ℕ} (σ : EMergeSpec ps k)
    (j : Fin (σ.toMergeSpec.grpMax + 1)) : EEntry Q :=
  ⟨(σ.groupF j).biUnion
      (fun i => (ps.get (Fin.cast (by simp : (ps.map toPre).length = ps.length) i)).s),
   ((σ.groupF j).image
      (fun i => (ps.get (Fin.cast (by simp : (ps.map toPre).length = ps.length) i)).r)).min' (by
     obtain ⟨i, hi⟩ := σ.groupF_nonempty j
     exact ⟨(ps.get (Fin.cast (by simp : (ps.map toPre).length = ps.length) i)).r,
       Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩)⟩

/-- **Bridge (g, group entry): `mergedEntryE` computes `mergedEntry`.** -/
theorem mergedEntryE_bridge [DecidableEq Q] (ps : ESlice Q) {k : ℕ} (σ : EMergeSpec ps k)
    (j : Fin (σ.toMergeSpec.grpMax + 1)) :
    toPre (mergedEntryE ps σ j) = mergedEntry (ps.map toPre) σ.toMergeSpec j := by
  have hmem_corr : ∀ x : ℕ, x ∈ (σ.groupF j).image
        (fun i => (ps.get (Fin.cast (by simp : (ps.map toPre).length = ps.length) i)).r) ↔
      x ∈ ({x | ∃ i : Fin (ps.map toPre).length,
        σ.toMergeSpec.grp i = (j : ℕ) ∧ ((ps.map toPre).get i).r = x} : Set ℕ) := by
    intro x
    constructor
    · intro hx
      obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hx
      refine ⟨i, (mem_groupF σ j i).mp hi, ?_⟩
      rw [get_map_toPre_r]
      exact hix
    · intro hx
      obtain ⟨i, hi, hix⟩ := hx
      refine Finset.mem_image.mpr ⟨i, (mem_groupF σ j i).mpr hi, ?_⟩
      exact (get_map_toPre_r ps i) ▸ hix
  have hset : (↑(mergedEntryE ps σ j).s : Set Q)
      = (mergedEntry (ps.map toPre) σ.toMergeSpec j).s := by
    ext q
    rw [mem_mergedEntry_s]
    rw [mergedEntryE, Finset.coe_biUnion]
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi, hq⟩
      refine ⟨i, (mem_groupF σ j i).mp hi, ?_⟩
      change q ∈ (((ps.map toPre).get i)).s
      rw [get_map_toPre_s]
      exact hq
    · rintro ⟨i, hi, hq⟩
      refine ⟨i, (mem_groupF σ j i).mpr hi, ?_⟩
      change q ∈ (↑((ps.get (Fin.cast (by simp : (ps.map toPre).length = ps.length) i)).s) : Set Q)
      exact (get_map_toPre_s ps i) ▸ hq
  have hrank : (mergedEntryE ps σ j).r = (mergedEntry (ps.map toPre) σ.toMergeSpec j).r := by
    rw [mergedEntryE, mergedEntry]
    have hgimg_ne : ((σ.groupF j).image
        (fun i =>
          (ps.get (Fin.cast (by simp : (ps.map toPre).length = ps.length) i)).r)).Nonempty := by
      obtain ⟨i, hi⟩ := σ.groupF_nonempty j
      exact ⟨_, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
    apply le_antisymm
    · have hS_ne : (Set.Nonempty fun x => ∃ i : Fin (ps.map toPre).length,
          σ.toMergeSpec.grp i = (j : ℕ) ∧ ((ps.map toPre).get i).r = x) :=
        ⟨_, (hmem_corr _).mp (Finset.min'_mem _ hgimg_ne)⟩
      exact Finset.min'_le _ _ ((hmem_corr _).mpr (Nat.sInf_mem hS_ne))
    · exact Nat.sInf_le ((hmem_corr _).mp (Finset.min'_mem _ hgimg_ne))
  exact congrArg₂ (fun (a : Set Q) (b : ℕ) => (⟨a, b⟩ : PreEntry Q)) hset hrank

/-- The executable general merge: the grouped pre-slice. -/
def mergeSliceGE [DecidableEq Q] (ps : ESlice Q) {k : ℕ} (σ : EMergeSpec ps k) : ESlice Q :=
  List.ofFn (mergedEntryE ps σ)

/-- **Bridge (g, merge): the executable general merge computes `mergeSlice`
    at the corresponding abstract spec.** -/
theorem mergeSlice_bridge_gen [DecidableEq Q] (ps : ESlice Q) {k : ℕ} (σ : EMergeSpec ps k) :
    (mergeSliceGE ps σ).map toPre = mergeSlice (ps.map toPre) σ.toMergeSpec := by
  rw [mergeSliceGE, mergeSlice_eq, List.map_ofFn]
  congr 1
  funext j
  exact mergedEntryE_bridge ps σ j

/-- **Bridge (stage 4, common prefix): after `step` and `prune`, the
    executable slice/priority map to the abstract ones.**  Shared by the
    identity and generic transition bridges. -/
lemma prune_step_result_bridge [Fintype Q] [DecidableEq Q] {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    {poolSize poolSizeE : ℕ} (c : Component Q poolSize) (cE : EComponent Q poolSizeE)
    (h : ComponentCorr c cE) (hpool : poolSize = poolSizeE) (x : Symbol)
    (dec : ∀ s : Set Q, Decidable s.Nonempty) :
    toPruneResult (pruneE (stepE δ F cE x)) = prune (step nba c x) (dec := dec) := by
  have hs := step_bridge δ hδ F hF c cE h hpool x
  have hp := prune_bridge dec (stepE δ F cE x)
  rwa [hs] at hp

/-- **Bridge (stage 4, common prefix): after `step` and `prune`, the
    executable slice/priority map to the abstract ones.**  Shared by the
    identity and generic transition bridges. -/
lemma prune_step_slice_bridge [Fintype Q] [DecidableEq Q] {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    {poolSize poolSizeE : ℕ} (c : Component Q poolSize) (cE : EComponent Q poolSizeE)
    (h : ComponentCorr c cE) (hpool : poolSize = poolSizeE) (x : Symbol)
    (dec : ∀ s : Set Q, Decidable s.Nonempty) :
    (pruneE (stepE δ F cE x)).slice.map toPre
        = (prune (step nba c x) (dec := dec)).slice
      ∧ (pruneE (stepE δ F cE x)).priority
        = (prune (step nba c x) (dec := dec)).priority := by
  have h := prune_step_result_bridge δ hδ F hF c cE h hpool x dec
  exact ⟨congrArg PruneResult.slice h, congrArg PruneResult.priority h⟩

/-- **Bridge (stage 4, transition): the full executable transition computes
    `step → prune → merge (identity) → normalize`**, with the emitted priority
    equal to the abstract `prune`'s priority.  `hpos` is the transition
    hypothesis (the pruned slice is nonempty — the same role as `htrans`).
    Pipeline reference: `step`/`prune`/`normalize` are det:389–443. -/
theorem transition_bridge [Fintype Q] [DecidableEq Q] {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    {poolSize poolSizeE : ℕ} (c : Component Q poolSize) (cE : EComponent Q poolSizeE)
    (h : ComponentCorr c cE) (hpool : poolSize = poolSizeE) (x : Symbol)
    (dec : ∀ s : Set Q, Decidable s.Nonempty)
    (hpos : 0 < (prune (step nba c x) (dec := dec)).slice.length) :
    (transitionE δ F cE x).1.map toPre
      = normalize (mergeSlice (prune (step nba c x) (dec := dec)).slice
          (identityMergeSpec (prune (step nba c x) (dec := dec)).slice
            (prune (step nba c x) (dec := dec)).domRank hpos)) ∧
    (transitionE δ F cE x).2 = (prune (step nba c x) (dec := dec)).priority := by
  obtain ⟨hslice, hprio⟩ := prune_step_slice_bridge δ hδ F hF c cE h hpool x dec
  have hneE : 0 < (pruneE (stepE δ F cE x)).slice.length := by
    by_contra h0
    rw [not_lt, Nat.le_zero] at h0
    have := congrArg List.length hslice
    simp only [List.length_map] at this
    rw [h0] at this
    omega
  have hm := mergeSlice_bridge (pruneE (stepE δ F cE x)).slice
    (prune (step nba c x) (dec := dec)).domRank hneE
  have hn := normalize_bridge (mergeSliceE (pruneE (stepE δ F cE x)).slice)
  constructor
  · rw [transitionE]
    dsimp only
    rw [hn, hm, mergeSlice_identity, hslice, mergeSlice_identity hpos]
  · rw [transitionE]
    dsimp only
    exact hprio

/-! ## Multi-step execution (a word runner)

`transitionE` is one step; wrapping the normalized output back into a
component (the mirror of `preSliceToComponent`) and folding over the word
runs the DPA.  The rank-in-range invariant of normalized slices (`normalizeE_rank_lt_length`,
transported from the abstract `normalize_rank_lt_length`) is what lets the
recursion carry the `Fin` ranks. -/

/-- `normalizeE`'s ranks are in range — the executable rank bound follows
    from the abstract `normalize_rank_lt_length` transported along
    `normalize_bridge` (no duplicated list arithmetic). -/
lemma normalizeE_rank_lt_length (ps : ESlice Q) (i : ℕ) (h : i < ps.length) :
    ((normalizeE ps)[i]'(by
      rw [show (normalizeE ps).length = ps.length from List.length_mapIdx]; exact h)).r
      < ps.length := by
  have hlenE : (normalizeE ps).length = ps.length := List.length_mapIdx
  have hE : i < (normalizeE ps).length := by rw [hlenE]; exact h
  have hm : i < ((normalizeE ps).map toPre).length := by rw [List.length_map]; exact hE
  have hn : i < (normalize (ps.map toPre)).length := by
    rw [normalize_length, List.length_map]; exact h
  have hmap := List.getElem_of_eq (normalize_bridge ps) (i := i) hm
  have hrank : ((normalizeE ps)[i]'hE).r = ((normalize (ps.map toPre))[i]'hn).r :=
    calc ((normalizeE ps)[i]'hE).r
        = (((normalizeE ps).map toPre)[i]'hm).r := by rw [List.getElem_map]; rfl
      _ = ((normalize (ps.map toPre))[i]'hn).r := congrArg PreEntry.r hmap
  have hlt := normalize_rank_lt_length (ps.map toPre) i (by rw [List.length_map]; exact h)
  rw [← hrank, List.length_map] at hlt
  exact hlt

/-- Wrap a (normalized) slice as a component: the executable mirror of
    `preSliceToComponent` (sets from the entries, ranks as `Fin`s). -/
def componentOfE (ps : ESlice Q)
    (h : ∀ i : Fin ps.length, (ps.get i).r < ps.length) :
    EComponent Q ps.length :=
  { arity := ps.length
  , sets := fun i => (ps.get i).s
  , rank := fun i => ⟨(ps.get i).r, h i⟩ }

/-- Fin-indexed form of `normalizeE_rank_lt_length` (the invariant the
    runner carries between steps). -/
lemma normalizeE_rank_lt_length_fin (ps : ESlice Q) :
    ∀ i : Fin (normalizeE ps).length,
      ((normalizeE ps).get i).r < (normalizeE ps).length := by
  intro i
  have hb : i.val < ps.length := by
    have := i.isLt
    simp only [normalizeE, List.length_mapIdx] at this
    exact this
  have hh := normalizeE_rank_lt_length ps i.val hb
  calc ((normalizeE ps).get i).r
      = ((normalizeE ps)[i.val]'(by simp only [normalizeE, List.length_mapIdx]; exact hb)).r := by
        rw [List.get_eq_getElem]
    _ < ps.length := hh
    _ = (normalizeE ps).length := (List.length_mapIdx).symm

/-- One slice-to-slice executable transition, carrying the rank-in-range
    invariant of its output (so runs can be iterated without defeq games). -/
def nextSliceE [Fintype Q] [DecidableEq Q] (δ : Q → Symbol → Finset Q)
    (F : Finset Q) (ps : ESlice Q)
    (h : ∀ i : Fin ps.length, (ps.get i).r < ps.length) (x : Symbol) :
    { ps' : ESlice Q // ∀ i : Fin ps'.length, (ps'.get i).r < ps'.length } × ℕ :=
  ⟨⟨normalizeE (mergeSliceE (pruneE (stepE δ F (componentOfE ps h) x)).slice),
    normalizeE_rank_lt_length_fin _⟩,
   (pruneE (stepE δ F (componentOfE ps h) x)).priority⟩

/-- **Run the executable DPA over a finite word:** each element of the result
    is the normalized macro-state slice after one transition, paired with the
    emitted priority.  (Each step is justified by `transition_bridge` — the
    mirror provably computes the abstract pipeline.) -/
def runE [Fintype Q] [DecidableEq Q] (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (ps : ESlice Q) (h : ∀ i : Fin ps.length, (ps.get i).r < ps.length) :
    List Symbol → List (ESlice Q × ℕ)
  | [] => []
  | x :: w =>
    let r := nextSliceE δ F ps h x
    (r.1.1, r.2) :: runE δ F r.1.1 r.1.2 w

/-- The example's starting macro-state as a slice (ranks 0-based). -/
def exInitSlice : ESlice (Fin 6) :=
  [⟨{2}, 2⟩, ⟨{3}, 4⟩, ⟨{1}, 1⟩, ⟨{5}, 5⟩, ⟨{4}, 3⟩, ⟨{0}, 0⟩]

-- Run the example four transitions deep (word `x x x x`).

/-- The priority sequence of the example over four `x`-steps. -/
theorem ex_run :
    (runE exδ exF exInitSlice (by decide) [(), (), (), ()]).map (·.2)
      = [2, 2, 2, 2] := by
  decide

/-! ## From an NBA to a DPA (the packaging)

`succImage`/`acceptE` realize the NBA's relation and accepting set as finite
data; `DState` is the DPA's state space (normalized macro-state slices with
the rank-in-range invariant); `determinizeE` assembles the DPA; `reach` is
the reachable-state driver.  `determinize_spec` connects the DPA's
transition and priority to the abstract pipeline through
`transition_bridge`. -/

/-- The successor image of a state under a letter, as finite data. -/
def succImage [Fintype Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    (q : Q) (x : Symbol) : Finset Q :=
  Finset.univ.filter (fun q' => nba.Tr q x q')

/-- The accepting set as finite data. -/
def acceptE [Fintype Q] (nba : NA.Buchi Q Symbol)
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)] :
    Finset Q :=
  Finset.univ.filter (fun q => q ∈ nba.accept)

lemma mem_succImage [Fintype Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    (q : Q) (x : Symbol) (q' : Q) :
    q' ∈ succImage nba q x ↔ nba.Tr q x q' := by
  simp [succImage]

lemma coe_acceptE [Fintype Q] (nba : NA.Buchi Q Symbol)
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)] :
    ↑(acceptE nba) = nba.accept := by
  ext q
  simp [acceptE]

/-- The DPA's state space: normalized macro-state slices whose ranks are in
    range (the invariant `normalize`'s density provides). -/
abbrev DState (Q : Type*) :=
  { ps : ESlice Q // ∀ i : Fin ps.length, (ps.get i).r < ps.length }

instance [DecidableEq Q] : DecidableEq (DState Q) :=
  fun a b => decidable_of_iff (a.1 = b.1)
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- A slice with length at most `N` and ranks below `N` — the finite state
    space in which the construction's reachable configurations live. -/
abbrev BState (Q : Type*) (N : ℕ) :=
  { ps : ESlice Q // ps.length ≤ N ∧ ∀ i : Fin ps.length, (ps.get i).r < N }

/-- Encoding of a bounded slice as `Fin N → Option (Finset Q × Fin N)` (the
    list padded with `none`). -/
def BState.toFun (N : ℕ) (l : BState Q N) : Fin N → Option (Finset Q × Fin N) :=
  fun i =>
    if h : i.1 < l.1.length then
      some ((l.1[i.1]'h).s, ⟨(l.1[i.1]'h).r, l.2.2 ⟨i.1, h⟩⟩)
    else none

/-- **The bounded slices form a finite type** (via the padded encoding). -/
noncomputable instance [Fintype Q] (N : ℕ) : Fintype (BState Q N) :=
  Fintype.ofInjective (BState.toFun (Q := Q) N) (by
    intro a b hab
    apply Subtype.ext
    apply List.ext_getElem?
    intro i
    by_cases hi : i < N
    · have h := congr_fun hab ⟨i, hi⟩
      by_cases ha : i < a.1.length
      · have hb : i < b.1.length := by
          by_contra hb
          have ha' : a.toFun N ⟨i, hi⟩
              = some ((a.1[i]'ha).s, ⟨(a.1[i]'ha).r,
                  a.2.2 ⟨i, ha⟩⟩) := by
            simp only [BState.toFun, dite_eq_left ha]
          have hb' : b.toFun N ⟨i, hi⟩ = none := by
            simp only [BState.toFun, dite_eq_right hb]
          rw [ha', hb'] at h
          exact absurd h (by simp)
        have ha' : a.toFun N ⟨i, hi⟩
            = some ((a.1[i]'ha).s, ⟨(a.1[i]'ha).r,
                a.2.2 ⟨i, ha⟩⟩) := by
          simp only [BState.toFun, dite_eq_left ha]
        have hb' : b.toFun N ⟨i, hi⟩
            = some ((b.1[i]'hb).s, ⟨(b.1[i]'hb).r,
                b.2.2 ⟨i, hb⟩⟩) := by
          simp only [BState.toFun, dite_eq_left hb]
        rw [ha', hb'] at h
        have hs : (a.1[i]'ha).s = (b.1[i]'hb).s :=
          congrArg Prod.fst (Option.some.inj h)
        have hr : (a.1[i]'ha).r = (b.1[i]'hb).r :=
          congrArg (fun p : Finset Q × Fin N => (p.2 : ℕ)) (Option.some.inj h)
        rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
        exact congrArg some (congrArg₂ EEntry.mk hs hr)
      · have hb : ¬ i < b.1.length := by
          by_contra hb
          have ha' : a.toFun N ⟨i, hi⟩ = none := by
            simp only [BState.toFun, dite_eq_right ha]
          have hb' : b.toFun N ⟨i, hi⟩
              = some ((b.1[i]'hb).s, ⟨(b.1[i]'hb).r,
                  b.2.2 ⟨i, hb⟩⟩) := by
            simp only [BState.toFun, dite_eq_left hb]
          rw [ha', hb'] at h
          exact absurd h (by simp)
        rw [List.getElem?_eq_none (by omega : a.1.length ≤ i),
          List.getElem?_eq_none (by omega : b.1.length ≤ i)]
    · rw [List.getElem?_eq_none (by have := a.2.1; omega),
        List.getElem?_eq_none (by have := b.2.1; omega)])

/-- The transition function of the executable DPA (slice-to-slice). -/
def dtr [Fintype Q] [DecidableEq Q] (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (c : DState Q) (x : Symbol) : DState Q :=
  (nextSliceE δ F c.1 c.2 x).1

/-- The priority function of the executable DPA. -/
def dprio [Fintype Q] [DecidableEq Q] (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (c : DState Q) (x : Symbol) : ℕ :=
  (nextSliceE δ F c.1 c.2 x).2

/-- **`determinizeE`: the executable DPA built from an NBA** (its relation
    and accepting set) and a start macro-state slice (det:214–451). -/
def determinizeE [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (startSlice : ESlice Q)
    (hstart : ∀ i : Fin startSlice.length, (startSlice.get i).r < startSlice.length) :
    DPA (DState Q) Symbol where
  tr c x := dtr (succImage nba) (acceptE nba) c x
  start := ⟨startSlice, hstart⟩
  prio c x := dprio (succImage nba) (acceptE nba) c x

/-- **Reachable-state driver:** `reach δ F c n` is the set of states
    reachable from `c` within `n` transitions (the DPA state space grows
    toward its fixed point as `n` covers the word length). -/
def reach [Fintype Q] [DecidableEq Q] [Fintype Symbol]
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (c : DState Q) : ℕ → Finset (DState Q)
  | 0 => {c}
  | n + 1 =>
    let R := reach δ F c n
    R ∪ R.biUnion (fun c' => Finset.univ.image (fun x => dtr δ F c' x))
/-- The bounded `DState`s form a finite type (injection into `BState`). -/
noncomputable instance [Fintype Q] : Fintype {c : DState Q // c.1.length ≤ Fintype.card Q} :=
  Fintype.ofInjective
    (fun c => (⟨c.1.1, ⟨c.2, fun i => lt_of_lt_of_le (c.1.2 i) c.2⟩⟩ :
      BState Q (Fintype.card Q)))
    (by
      intro a b h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun x : BState Q (Fintype.card Q) => x.1) h)


/-- A slice is *valid* when all entries are nonempty and pairwise disjoint
    (the shape of every reachable pipeline state). -/
def SliceValid (ps : ESlice Q) : Prop :=
  (∀ i : Fin ps.length, (ps.get i).s.Nonempty) ∧
    ps.Pairwise (fun a b => Disjoint a.s b.s)



/-! ## Totality: the transition hypothesis is free for total NBAs

For a total NBA (every state has a successor on every letter) the pruned
slice is never empty — so `determinize_spec`'s `hpos` can be discharged. -/

/-- **The pruned step slice is nonempty for a total NBA.**  A state of the
    component has a successor, which lands in some reduced-successor set,
    hence in a nonempty step entry, which survives `prune`. -/
theorem prune_step_slice_nonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (dec : ∀ s : Set Q, Decidable s.Nonempty) :
    0 < (prune (step nba c x) (dec := dec)).slice.length := by
  -- a state of the component
  have hQt : c.Qt.Nonempty :=
    ⟨(c.nonempty ⟨0, c.arity_pos⟩).choose,
      Set.mem_iUnion.mpr ⟨⟨0, c.arity_pos⟩, (c.nonempty ⟨0, c.arity_pos⟩).choose_spec⟩⟩
  obtain ⟨q, hq⟩ := hQt
  obtain ⟨q', hq'⟩ := htotal q x
  have hq'img : q' ∈ nba.setImage c.Qt x := by
    rw [LTS.mem_setImage]
    exact ⟨q, hq, hq'⟩
  have hq'union : q' ∈ ⋃ j : Fin c.arity, reducedSucc nba c j x := by
    rw [reducedSucc_union_eq_image]
    exact hq'img
  rw [Set.mem_iUnion] at hq'union
  obtain ⟨k, hk⟩ := hq'union
  rw [reducedSucc_eq_leftChild_union_rightChild] at hk
  rcases hk with hk | hk
  · -- the left child of k is nonempty
    obtain ⟨e', he'mem, _⟩ := nonempty_entry_survives_prune (step nba c x)
      ⟨leftChild nba c k x, poolSize + (k : ℕ)⟩
      (leftChild_rank_is_fresh nba c k x) ⟨q', hk⟩ (dec := dec)
    exact List.length_pos_iff.mpr (List.ne_nil_of_mem he'mem)
  · -- the right child of k is nonempty
    obtain ⟨e', he'mem, _⟩ := nonempty_entry_survives_prune (step nba c x)
      ⟨rightChild nba c k x, ((c.rank k : ℕ))⟩
      (rightChild_rank_is_original nba c k x) ⟨q', hk⟩ (dec := dec)
    exact List.length_pos_iff.mpr (List.ne_nil_of_mem he'mem)

/-- **Correctness of the packaged DPA against the abstract pipeline:** for
    any abstract component matching a DPA state (`ComponentCorr`), the DPA's
    transition computes `normalize (mergeSlice (prune (step …)))` on the
    slice (det:214–451), and its priority computes the abstract `prune`'s
    priority — by `transition_bridge`. -/
theorem determinize_spec [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (startSlice : ESlice Q)
    (hstart : ∀ i : Fin startSlice.length, (startSlice.get i).r < startSlice.length)
    (c : DState Q)
    (dec : ∀ s : Set Q, Decidable s.Nonempty)
    {nAbs : ℕ} (cAbs : Component Q nAbs)
    (hpool : nAbs = c.1.length)
    (hc : ComponentCorr cAbs (componentOfE c.1 c.2)) (x : Symbol)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    (determinizeE nba startSlice hstart).prio c x
        = (prune (step nba cAbs x) (dec := dec)).priority ∧
      ((determinizeE nba startSlice hstart).tr c x).1.map toPre
        = normalize (mergeSlice (prune (step nba cAbs x) (dec := dec)).slice
            (identityMergeSpec (prune (step nba cAbs x) (dec := dec)).slice
              (prune (step nba cAbs x) (dec := dec)).domRank
                (prune_step_slice_nonempty nba htotal cAbs x dec))) := by
  have hpos := prune_step_slice_nonempty nba htotal cAbs x dec
  have hb := transition_bridge (succImage nba) (mem_succImage nba) (acceptE nba)
    (coe_acceptE nba) cAbs (componentOfE c.1 c.2) hc hpool x dec hpos
  exact ⟨hb.2, hb.1⟩

/-! ### The thesis example as an NBA, determinized

The example's transition relation as a concrete `NA.Buchi`: graph
`q₀↦q₀, q₁↦q₁, q₂↦{q₁,q₂}, q₃↦q₃, q₄↦q₄, q₅↦q₅`, accepting
`{q₂, q₃, q₅}`. -/

/-- The example's transition graph. -/
def exGraph : Finset (Fin 6 × Fin 6) :=
  {(0, 0), (1, 1), (2, 1), (2, 2), (3, 3), (4, 4), (5, 5)}

/-- The example NBA. -/
def exNBA : NA.Buchi (Fin 6) Unit where
  Tr q _ q' := (q, q') ∈ exGraph
  start := {0}
  accept := {2, 3, 5}

-- The example's DPA transition and priority agree with the executable mirror.

-- Reachable states of the example after `n` steps (it stabilizes at 2).


/-! ## The generic transition, the executable max-collapse and strategies -/

/-- **One generic executable transition** (`stepE → pruneE → mergeSliceGE
    → normalizeE`), returning the normalized slice plus the priority. -/
def transitionGE [Fintype Q] [DecidableEq Q] (δ : Q → Symbol → Finset Q)
    (F : Finset Q) {poolSize : ℕ} (c : EComponent Q poolSize) (x : Symbol)
    (σE : EMergeSpec (pruneE (stepE δ F c x)).slice (pruneE (stepE δ F c x)).domRank) :
    ESlice Q × ℕ :=
  let pr := pruneE (stepE δ F c x)
  (normalizeE (mergeSliceGE pr.slice σE), pr.priority)

/-- **Bridge (g, transition): the generic executable transition computes
    `step → prune → merge (σE.toMergeSpec) → normalize`**, with the emitted
    priority equal to the abstract `prune`'s priority. -/
theorem transition_bridge_gen [Fintype Q] [DecidableEq Q] {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    {poolSize poolSizeE : ℕ} (c : Component Q poolSize) (cE : EComponent Q poolSizeE)
    (h : ComponentCorr c cE) (hpool : poolSize = poolSizeE) (x : Symbol)
    (dec : ∀ s : Set Q, Decidable s.Nonempty)
    (σE : EMergeSpec (pruneE (stepE δ F cE x)).slice (pruneE (stepE δ F cE x)).domRank) :
    (transitionGE δ F cE x σE).1.map toPre
      = normalize (mergeSlice ((pruneE (stepE δ F cE x)).slice.map toPre) σE.toMergeSpec)
    ∧ (transitionGE δ F cE x σE).2 = (prune (step nba c x) (dec := dec)).priority := by
  obtain ⟨hslice, hprio⟩ := prune_step_slice_bridge δ hδ F hF c cE h hpool x dec
  have hm := mergeSlice_bridge_gen (pruneE (stepE δ F cE x)).slice σE
  have hn := normalize_bridge (mergeSliceGE (pruneE (stepE δ F cE x)).slice σE)
  constructor
  · rw [transitionGE]
    dsimp only
    rw [hn, hm]
  · rw [transitionGE]
    dsimp only
    exact hprio

/-! ## The executable max-collapse strategy -/

/-- The forcing predicate for a group boundary between `j` and `j+1`: C1
    (`rank < k` on either side) or C2 (`ps[j]` carries the rank `k`). -/
def bannedAt (ps : ESlice Q) (k j : ℕ) : Bool :=
  if hj : j + 1 < ps.length then
    decide ((ps[j]'(Nat.lt_of_succ_lt hj)).r < k
      ∨ (ps[j + 1]'hj).r < k
      ∨ (ps[j]'(Nat.lt_of_succ_lt hj)).r = k)
  else false

lemma bannedAt_true {ps : ESlice Q} {k j : ℕ} (hj : j + 1 < ps.length) :
    bannedAt ps k j = true ↔
      (ps[j]'(Nat.lt_of_succ_lt hj)).r < k
        ∨ (ps[j + 1]'hj).r < k
        ∨ (ps[j]'(Nat.lt_of_succ_lt hj)).r = k := by
  simp only [bannedAt, dite_eq_left hj, decide_eq_true_iff]

/-- The greedy max-collapse group label: the number of forced boundaries
    strictly before `i` (the coarsest admissible partition). -/
def maxCollapseGrp (ps : ESlice Q) (k : ℕ) (i : Fin ps.length) : ℕ :=
  ((List.range (i : ℕ)).filter (bannedAt ps k)).length

/-- Nat-indexed form of the label. -/
def maxCollapseGrpNat (ps : ESlice Q) (k n : ℕ) : ℕ :=
  ((List.range n).filter (bannedAt ps k)).length

lemma maxCollapseGrpNat_succ (n : ℕ) :
    maxCollapseGrpNat ps k (n + 1)
      = maxCollapseGrpNat ps k n + (if bannedAt ps k n then 1 else 0) := by
  simp only [maxCollapseGrpNat]
  rw [List.range_succ, List.filter_append, List.length_append]
  congr 1
  by_cases hb : bannedAt ps k n <;> simp [hb]

lemma maxCollapseGrpNat_le_succ (n : ℕ) :
    maxCollapseGrpNat ps k n ≤ maxCollapseGrpNat ps k (n + 1) := by
  rw [maxCollapseGrpNat_succ]
  split <;> omega

lemma maxCollapseGrpNat_mono {n m : ℕ} (h : n ≤ m) :
    maxCollapseGrpNat ps k n ≤ maxCollapseGrpNat ps k m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (maxCollapseGrpNat_le_succ _)

private lemma maxCollapseGrp_succ_of_banned {ps : ESlice Q} {k : ℕ} (l : Fin ps.length)
    (hj : (l : ℕ) + 1 < ps.length) (hb : bannedAt ps k (l : ℕ) = true) :
    maxCollapseGrp ps k ⟨(l : ℕ) + 1, hj⟩ = maxCollapseGrp ps k l + 1 := by
  have hs := maxCollapseGrpNat_succ (ps := ps) (k := k) (l : ℕ)
  rw [show maxCollapseGrp ps k l = maxCollapseGrpNat ps k l from rfl,
    show maxCollapseGrp ps k ⟨(l : ℕ) + 1, hj⟩ = maxCollapseGrpNat ps k ((l : ℕ) + 1) from rfl,
    hs, hb]
  simp

/-- The executable max-collapse spec. -/
def maxCollapseEMergeSpec (ps : ESlice Q) (k : ℕ) (hne : 0 < ps.length) : EMergeSpec ps k where
  ps_ne := hne
  grp := maxCollapseGrp ps k
  mono := fun i j hij => maxCollapseGrpNat_mono hij
  start0 := by simp [maxCollapseGrp]
  noSkip := fun i h => by
    have hs : maxCollapseGrp ps k ⟨(i : ℕ) + 1, h⟩
        = maxCollapseGrp ps k i + (if bannedAt ps k (i : ℕ) then 1 else 0) := by
      rw [show maxCollapseGrp ps k ⟨(i : ℕ) + 1, h⟩
          = maxCollapseGrpNat ps k ((i : ℕ) + 1) from rfl,
        show maxCollapseGrp ps k i = maxCollapseGrpNat ps k (i : ℕ) from rfl,
        maxCollapseGrpNat_succ]
    rw [hs]
    split <;> omega
  lt_k_single := fun l hl i hi => by
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · -- i < l: the boundary at l-1 is forced
      have hlpos : 0 < (l : ℕ) := by omega
      have hj : (l : ℕ) - 1 + 1 < ps.length := by omega
      have hb : bannedAt ps k ((l : ℕ) - 1) = true := by
        rw [bannedAt_true hj]
        right; left
        have hidx : ((l : ℕ) - 1) + 1 = (l : ℕ) := by omega
        have hentry : (ps.get ⟨((l : ℕ) - 1) + 1, hj⟩ : EEntry Q).r = (ps.get l).r := by
          have hfin : (⟨((l : ℕ) - 1) + 1, hj⟩ : Fin ps.length) = l := Fin.ext hidx
          rw [hfin]
        change (ps.get ⟨((l : ℕ) - 1) + 1, hj⟩ : EEntry Q).r < k
        rw [hentry]
        exact hl
      have hsucc : maxCollapseGrp ps k l
          = maxCollapseGrp ps k ⟨(l : ℕ) - 1, Nat.lt_of_succ_lt hj⟩ + 1 := by
        have hs := maxCollapseGrpNat_succ (ps := ps) (k := k) ((l : ℕ) - 1)
        rw [show maxCollapseGrp ps k ⟨(l : ℕ) - 1, Nat.lt_of_succ_lt hj⟩
            = maxCollapseGrpNat ps k ((l : ℕ) - 1) from rfl,
          show maxCollapseGrp ps k l = maxCollapseGrpNat ps k (l : ℕ) from rfl,
          show (l : ℕ) = (l : ℕ) - 1 + 1 from by omega,
          hs, hb]
        simp
      have hle : maxCollapseGrp ps k i ≤ maxCollapseGrp ps k ⟨(l : ℕ) - 1, Nat.lt_of_succ_lt hj⟩ :=
        maxCollapseGrpNat_mono (n := (i : ℕ)) (m := (l : ℕ) - 1) (by omega)
      omega
    · -- i > l: the boundary at l is forced
      have hj : (l : ℕ) + 1 < ps.length := by omega
      have hb : bannedAt ps k (l : ℕ) = true := by
        rw [bannedAt_true hj]
        left
        exact hl
      have hsucc := maxCollapseGrp_succ_of_banned l hj hb
      have hle : maxCollapseGrp ps k ⟨(l : ℕ) + 1, hj⟩ ≤ maxCollapseGrp ps k i :=
        maxCollapseGrpNat_mono (n := (l : ℕ) + 1) (m := (i : ℕ)) (by omega)
      omega
  eq_k_right := fun l hl i hi => by
    have hj : (l : ℕ) + 1 < ps.length := by omega
    have hb : bannedAt ps k (l : ℕ) = true := by
      rw [bannedAt_true hj]
      right; right
      exact hl
    have hsucc := maxCollapseGrp_succ_of_banned l hj hb
    have hle : maxCollapseGrp ps k ⟨(l : ℕ) + 1, hj⟩ ≤ maxCollapseGrp ps k i :=
      maxCollapseGrpNat_mono (n := (l : ℕ) + 1) (m := (i : ℕ)) (by omega)
    omega

/-! ## The executable max-collapse is the abstract max-collapse

The abstract `maxCollapseSpec` groups by the greedy `groupEnd`; the executable
`maxCollapseEMergeSpec` counts forced boundaries `bannedAt`.  The bridge is
the forced-boundary predicate `maxBanned` (defined next to `maxCollapseSpec`):
`bannedAt ps k j = maxBanned (ps.map toPre) k j`, so the executable label is
the abstract count (`maxCollapseGrp_eq_count`). -/

/-- The executable forced-boundary predicate is the abstract one on the
    coerced slice. -/
lemma bannedAt_eq_maxBanned (ps : ESlice Q) (k j : ℕ) :
    bannedAt ps k j = maxBanned (ps.map toPre) k j := by
  by_cases hj : j + 1 < ps.length
  · have hj' : j + 1 < (ps.map toPre).length := by simpa using hj
    apply Bool.eq_iff_iff.mpr
    rw [bannedAt_true hj, maxBanned_true hj']
    simp only [List.getElem_map, toPre]
  · have hj' : ¬ j + 1 < (ps.map toPre).length := by simpa using hj
    simp only [bannedAt, maxBanned, dite_eq_right hj, dite_eq_right hj']

/-- The executable group label is the abstract count of forced boundaries. -/
lemma maxCollapseGrp_eq_count (ps : ESlice Q) (k : ℕ) (i : Fin ps.length) :
    maxCollapseGrp ps k i
      = ((List.range (i : ℕ)).filter (maxBanned (ps.map toPre) k)).length := by
  simp only [maxCollapseGrp]
  have hfun : bannedAt ps k = maxBanned (ps.map toPre) k :=
    funext (bannedAt_eq_maxBanned ps k)
  rw [hfun]

/-! ## The executable merge strategy interface -/

/-- An executable merge strategy: a total choice of `EMergeSpec`. -/
structure EMergeStrategy (Q : Type*) where
  /-- Choose a merge spec for a nonempty finite slice. -/
  choose : (ps : ESlice Q) → (k : ℕ) → (G : List ℕ) → 0 < ps.length → EMergeSpec ps k

/-- The identity (Muller–Schupp) executable strategy. -/
def identityEMergeStrategy : EMergeStrategy Q where
  choose ps k _G hne :=
    { ps_ne := hne
    , grp := fun i => (i : ℕ)
    , mono := fun i j hij => hij
    , start0 := rfl
    , noSkip := fun i h => by simp
    , lt_k_single := fun l hl i hi => hi
    , eq_k_right := fun l hl i hi => by simp only [ne_eq]; omega }

/-- The max-collapse executable strategy (the coarsest admissible grouping). -/
def maxCollapseEMergeStrategy : EMergeStrategy Q where
  choose ps k _G hne := maxCollapseEMergeSpec ps k hne

/-- The identity executable spec is the abstract identity spec. -/
lemma identityEMergeSpec_toMergeSpec (ps : ESlice Q) (k : ℕ) {G : List ℕ} (hne : 0 < ps.length) :
    (identityEMergeStrategy.choose ps k G hne).toMergeSpec
      = identityMergeSpec (ps.map toPre) k (by simpa using hne) := rfl

/-- Executable Safra subtree start (mirror of `safraStart`). -/
def safraStartE (ps : ESlice Q) (l : Fin ps.length) : ℕ :=
  let js : List ℕ :=
    (((List.range (l : ℕ)).attach).filter
      (fun j => (ps.get ⟨j.1, Nat.lt_trans (List.mem_range.mp j.2) l.isLt⟩).r
        ≤ (ps.get l).r)).map (·.1)
  if js = [] then 0 else js.foldr max 0 + 1

/-- Executable green predicate. -/
def safraGreenE (k : ℕ) (G : List ℕ) (r : ℕ) : Prop := r ∈ G ∧ k ≤ r

/-- Executable Safra cut predicate. -/
def safraCutE (ps : ESlice Q) (k : ℕ) (G : List ℕ) (b : ℕ) : Prop :=
  ¬ ∃ l : Fin ps.length, safraGreenE k G (ps.get l).r
    ∧ safraStartE ps l ≤ b - 1 ∧ b ≤ (l : ℕ)

/-- Boolean decision of `safraCutE` (computable). -/
def safraCutEB (ps : ESlice Q) (k : ℕ) (G : List ℕ) (b : ℕ) : Bool :=
  !(List.any (List.finRange ps.length) (fun l =>
      G.contains (ps.get l).r && Nat.ble k (ps.get l).r
        && Nat.ble (safraStartE ps l) (b - 1) && Nat.ble b (l : ℕ)))

/-- The rank projection commutes with mapping `toPre` (Nat index). -/
lemma map_toPre_getElem (ps : ESlice Q) (i : Fin ps.length)
    (h : i.1 < (ps.map toPre).length) :
    ((ps.map toPre)[i.1]'h).r = (ps.get i).r := by
  simp only [List.getElem_map, List.get_eq_getElem, toPre]

/-- The rank projection commutes with mapping `toPre` (Fin index). -/
lemma map_toPre_get (ps : ESlice Q) (i : Fin ps.length)
    (h : i.1 < (ps.map toPre).length) :
    ((ps.map toPre)[(⟨i.1, h⟩ : Fin (ps.map toPre).length)]).r = (ps.get i).r := by
  change ((ps.map toPre).get ⟨i.1, h⟩).r = (ps.get i).r
  simp only [List.get_eq_getElem, List.getElem_map, toPre]

/-- The executable start agrees with the abstract start on represented slices. -/
lemma safraStartE_eq (ps : ESlice Q) (l : Fin ps.length)
    (l' : Fin (ps.map toPre).length) (hl : (l' : ℕ) = (l : ℕ)) :
    safraStartE ps l = safraStart (ps.map toPre) l' := by
  have hl' : l' = ⟨(l : ℕ), by rw [List.length_map]; exact l.isLt⟩ := Fin.ext hl
  subst hl'
  have hjs : (((List.range (l : ℕ)).attach).filter
        (fun j => (ps.get ⟨j.1, Nat.lt_trans (List.mem_range.mp j.2) l.isLt⟩).r
          ≤ (ps.get l).r)).map (·.1)
      = (((List.range (l : ℕ)).attach).filter
        (fun j => ((ps.map toPre)[j.1]'(by
            have h := List.mem_range.mp j.2
            rw [List.length_map]
            omega)).r
          ≤ ((ps.map toPre)[(⟨(l : ℕ), by rw [List.length_map]; exact l.isLt⟩ :
              Fin (ps.map toPre).length)]).r)).map
          (·.1) := by
    apply congrArg (List.map Subtype.val)
    apply List.filter_congr
    intro j hj
    rw [decide_eq_decide]
    constructor
    · intro h
      rw [map_toPre_getElem ps ⟨j.1, Nat.lt_trans (List.mem_range.mp j.2) l.isLt⟩
          (by have h' := List.mem_range.mp j.2; rw [List.length_map]; omega),
        map_toPre_get ps l (by rw [List.length_map]; exact l.isLt)]
      exact h
    · intro h
      rw [← map_toPre_getElem ps ⟨j.1, Nat.lt_trans (List.mem_range.mp j.2) l.isLt⟩
          (by have h' := List.mem_range.mp j.2; rw [List.length_map]; omega),
        ← map_toPre_get ps l (by rw [List.length_map]; exact l.isLt)]
      exact h
  dsimp only [safraStartE, safraStart]
  rw [hjs]

/-- The executable cut predicate agrees with the abstract cut. -/
lemma safraCutE_iff (ps : ESlice Q) (k : ℕ) (G : List ℕ) (b : ℕ) :
    safraCutE ps k G b ↔ safraCut (ps.map toPre) k {n : ℕ | n ∈ G} b := by
  unfold safraCutE safraCut safraGreenE safraGreen
  constructor
  · rintro h ⟨lA, hgA, hsA, hbA⟩
    apply h
    refine ⟨⟨lA.1, lt_of_lt_of_eq lA.2 (List.length_map (f := toPre))⟩,
      ?_, ?_, ?_⟩
    · rw [map_toPre_get ps ⟨lA.1, lt_of_lt_of_eq lA.2 (List.length_map (f := toPre))⟩
        (by simpa using lA.2)] at hgA
      simpa only [Set.mem_ofPred_eq] using hgA
    · rw [safraStartE_eq ps _ lA rfl]
      exact hsA
    · exact hbA
  · rintro h ⟨l, hg, hs, hb⟩
    apply h
    refine ⟨⟨l.1, by rw [List.length_map]; exact l.2⟩, ?_, ?_, ?_⟩
    · rw [← map_toPre_get ps l (by rw [List.length_map]; exact l.2)] at hg
      simpa only [Set.mem_ofPred_eq] using hg
    · rw [← safraStartE_eq ps l ⟨l.1, by rw [List.length_map]; exact l.2⟩ rfl]
      exact hs
    · exact hb

/-- Boolean cut decision reflects the executable cut predicate. -/
lemma safraCutEB_eq_true_iff (ps : ESlice Q) (k : ℕ) (G : List ℕ) (b : ℕ) :
    safraCutEB ps k G b = true ↔ safraCutE ps k G b := by
  have hanyP : List.any (List.finRange ps.length)
      (fun l => G.contains (ps.get l).r && Nat.ble k (ps.get l).r
        && Nat.ble (safraStartE ps l) (b - 1) && Nat.ble b (l : ℕ)) = true
      ↔ ∃ l : Fin ps.length, safraGreenE k G (ps.get l).r
          ∧ safraStartE ps l ≤ b - 1 ∧ b ≤ (l : ℕ) := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨x, -, hp⟩
      simp only [Bool.and_eq_true, List.contains_iff_mem, Nat.ble_eq] at hp
      exact ⟨x, ⟨⟨hp.1.1.1, hp.1.1.2⟩, hp.1.2, hp.2⟩⟩
    · rintro ⟨x, hg, hs, hb⟩
      refine ⟨x, List.mem_finRange x, ?_⟩
      simp only [Bool.and_eq_true, List.contains_iff_mem, Nat.ble_eq]
      exact ⟨⟨⟨hg.1, hg.2⟩, hs⟩, hb⟩
  have hb : (Bool.not (List.any (List.finRange ps.length)
      (fun l => G.contains (ps.get l).r && Nat.ble k (ps.get l).r
        && Nat.ble (safraStartE ps l) (b - 1) && Nat.ble b (l : ℕ))) = true)
      ↔ ¬ (List.any (List.finRange ps.length)
      (fun l => G.contains (ps.get l).r && Nat.ble k (ps.get l).r
        && Nat.ble (safraStartE ps l) (b - 1) && Nat.ble b (l : ℕ)) = true) := by
    cases List.any (List.finRange ps.length)
      (fun l => G.contains (ps.get l).r && Nat.ble k (ps.get l).r
        && Nat.ble (safraStartE ps l) (b - 1) && Nat.ble b (l : ℕ)) <;> simp
  unfold safraCutE
  rw [show safraCutEB ps k G b = Bool.not (List.any (List.finRange ps.length)
      (fun l => G.contains (ps.get l).r && Nat.ble k (ps.get l).r
        && Nat.ble (safraStartE ps l) (b - 1) && Nat.ble b (l : ℕ))) from rfl,
    hb, hanyP]

/-- The executable Safra group-label recursion: `grp i = #{cut boundaries ≤ i}`. -/
def safraGrpFunE (ps : ESlice Q) (k : ℕ) (G : List ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => safraGrpFunE ps k G n + (if safraCutEB ps k G (n + 1) then 1 else 0)

@[simp] lemma safraGrpFunE_zero (ps : ESlice Q) (k : ℕ) (G : List ℕ) :
    safraGrpFunE ps k G 0 = 0 := rfl

@[simp] lemma safraGrpFunE_succ (ps : ESlice Q) (k : ℕ) (G : List ℕ) (n : ℕ) :
    safraGrpFunE ps k G (n + 1)
      = safraGrpFunE ps k G n + (if safraCutEB ps k G (n + 1) then 1 else 0) := rfl

/-- The executable Safra group label. -/
def safraGrpE (ps : ESlice Q) (k : ℕ) (G : List ℕ) (i : Fin ps.length) : ℕ :=
  safraGrpFunE ps k G (i : ℕ)

/-- The executable group-label recursion computes the abstract one. -/
lemma safraGrpFunE_eq (ps : ESlice Q) (k : ℕ) (G : List ℕ) (n : ℕ) :
    safraGrpFunE ps k G n = safraGrpFun (ps.map toPre) k {m : ℕ | m ∈ G} n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [safraGrpFunE_succ, safraGrpFun_succ, ih]
    congr 1
    by_cases h : safraCut (ps.map toPre) k {m : ℕ | m ∈ G} (n + 1)
    · have hE : safraCutE ps k G (n + 1) := (safraCutE_iff ps k G (n + 1)).mpr h
      rw [ite_eq_left ((safraCutEB_eq_true_iff ps k G (n + 1)).mpr hE), ite_eq_left h]
    · have hE : ¬ safraCutE ps k G (n + 1) :=
        fun hc => h ((safraCutE_iff ps k G (n + 1)).mp hc)
      rw [ite_eq_right (fun hc => hE ((safraCutEB_eq_true_iff ps k G (n + 1)).mp hc)),
        ite_eq_right h]

/-- The Safra emulation merge spec (executable). -/
def safraEMergeSpec (ps : ESlice Q) (k : ℕ) (G : List ℕ)
    (hne : 0 < ps.length) : EMergeSpec ps k where
  ps_ne := hne
  grp := safraGrpE ps k G
  mono := fun i j hij => by
    change safraGrpFunE ps k G (i : ℕ) ≤ safraGrpFunE ps k G (j : ℕ)
    rw [safraGrpFunE_eq, safraGrpFunE_eq]
    exact safraGrpFun_mono (ps.map toPre) k {m : ℕ | m ∈ G} (i : ℕ) (j : ℕ) hij
  start0 := rfl
  noSkip := fun i h => by
    change safraGrpFunE ps k G ((i : ℕ) + 1) ≤ safraGrpFunE ps k G (i : ℕ) + 1
    rw [safraGrpFunE_succ]
    split <;> omega
  lt_k_single := fun l hlk i hig => by
    by_cases hil : (i : ℕ) = (l : ℕ)
    · exact hil
    rcases Nat.lt_or_ge (i : ℕ) (l : ℕ) with hlt | hge
    · have higA : safraGrpFun (ps.map toPre) k {m : ℕ | m ∈ G} (i : ℕ)
          = safraGrpFun (ps.map toPre) k {m : ℕ | m ∈ G} (l : ℕ) := by
        rw [← safraGrpFunE_eq, ← safraGrpFunE_eq]
        exact hig
      have hnc : ¬ safraCut (ps.map toPre) k {m : ℕ | m ∈ G} (l : ℕ) :=
        safraGrpFun_no_cut (ps := ps.map toPre) (k := k) (G := {m : ℕ | m ∈ G})
          (b := (i : ℕ)) (l : ℕ) (by omega) higA (l : ℕ) (by omega) (by omega)
      have hkr := k_le_rank_of_not_cut_self (ps := ps.map toPre) (k := k)
        (G := {m : ℕ | m ∈ G}) (b := (l : ℕ)) (by rw [List.length_map]; exact l.isLt) hnc
      rw [map_toPre_getElem ps l (by rw [List.length_map]; exact l.isLt)] at hkr
      have hlk' : (ps.get l).r < k := hlk
      omega
    · have higA : safraGrpFun (ps.map toPre) k {m : ℕ | m ∈ G} (l : ℕ)
          = safraGrpFun (ps.map toPre) k {m : ℕ | m ∈ G} (i : ℕ) := by
        rw [← safraGrpFunE_eq, ← safraGrpFunE_eq]
        exact hig.symm
      have hnc : ¬ safraCut (ps.map toPre) k {m : ℕ | m ∈ G} ((l : ℕ) + 1) :=
        safraGrpFun_no_cut (ps := ps.map toPre) (k := k) (G := {m : ℕ | m ∈ G})
          (b := (l : ℕ)) (i : ℕ) (by omega) higA ((l : ℕ) + 1) (by omega) (by omega)
      have hkr := k_lt_rank_of_not_cut_succ (ps := ps.map toPre) (k := k)
        (G := {m : ℕ | m ∈ G}) (b := (l : ℕ)) (by rw [List.length_map]; exact l.isLt) hnc
      rw [map_toPre_getElem ps l (by rw [List.length_map]; exact l.isLt)] at hkr
      have hlk' : (ps.get l).r < k := hlk
      omega
  eq_k_right := fun l hlk i hli hig => by
    have higA : safraGrpFun (ps.map toPre) k {m : ℕ | m ∈ G} (l : ℕ)
        = safraGrpFun (ps.map toPre) k {m : ℕ | m ∈ G} (i : ℕ) := by
      rw [← safraGrpFunE_eq, ← safraGrpFunE_eq]
      exact hig.symm
    have hnc : ¬ safraCut (ps.map toPre) k {m : ℕ | m ∈ G} ((l : ℕ) + 1) :=
      safraGrpFun_no_cut (ps := ps.map toPre) (k := k) (G := {m : ℕ | m ∈ G})
        (b := (l : ℕ)) (i : ℕ) (by omega) higA ((l : ℕ) + 1) (by omega) (by omega)
    have hkr := k_lt_rank_of_not_cut_succ (ps := ps.map toPre) (k := k)
      (G := {m : ℕ | m ∈ G}) (b := (l : ℕ)) (by rw [List.length_map]; exact l.isLt) hnc
    rw [map_toPre_getElem ps l (by rw [List.length_map]; exact l.isLt)] at hkr
    have hlk' : (ps.get l).r = k := hlk
    omega

/-- The executable Safra strategy. -/
def safraEMergeStrategy (Q : Type*) : EMergeStrategy Q where
  choose ps k G hne := safraEMergeSpec ps k G hne


/-! ## The generic automaton `determinizeG` -/

/-- Merge with a strategy on a possibly-empty slice (the empty case needs no
    spec and merges to the empty slice). -/
def mergeSliceGEOpt [DecidableEq Q] (ps : ESlice Q) (k : ℕ) (G : List ℕ) (σs : EMergeStrategy Q) :
    ESlice Q :=
  if h : 0 < ps.length then mergeSliceGE ps (σs.choose ps k G h) else []

/-- One generic slice-to-slice executable transition (with the strategy). -/
def nextSliceGE [Fintype Q] [DecidableEq Q] (δ : Q → Symbol → Finset Q)
    (F : Finset Q) (σs : EMergeStrategy Q) (ps : ESlice Q)
    (h : ∀ i : Fin ps.length, (ps.get i).r < ps.length) (x : Symbol) :
    { ps' : ESlice Q // ∀ i : Fin ps'.length, (ps'.get i).r < ps'.length } × ℕ :=
  let pr := pruneE (stepE δ F (componentOfE ps h) x)
  ⟨⟨normalizeE (mergeSliceGEOpt pr.slice pr.domRank pr.green σs),
    normalizeE_rank_lt_length_fin _⟩, pr.priority⟩

/-- The generic executable transition function. -/
def dtrG [Fintype Q] [DecidableEq Q] (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (σs : EMergeStrategy Q) (c : DState Q) (x : Symbol) : DState Q :=
  (nextSliceGE δ F σs c.1 c.2 x).1

/-- The generic executable priority function. -/
def dprioG [Fintype Q] [DecidableEq Q] (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (σs : EMergeStrategy Q) (c : DState Q) (x : Symbol) : ℕ :=
  (nextSliceGE δ F σs c.1 c.2 x).2

/-- **`determinizeG`: the executable DPA built from an NBA and an executable
    merge strategy** (det:1092–1255; generalizing `determinizeE`, which is the
    identity strategy). -/
def determinizeG [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (σs : EMergeStrategy Q)
    (startSlice : ESlice Q)
    (hstart : ∀ i : Fin startSlice.length, (startSlice.get i).r < startSlice.length) :
    DPA (DState Q) Symbol where
  tr c x := dtrG (succImage nba) (acceptE nba) σs c x
  start := ⟨startSlice, hstart⟩
  prio c x := dprioG (succImage nba) (acceptE nba) σs c x


/-! ### The identity strategy is the executable identity pipeline

`determinizeG` at `identityEMergeStrategy` is `determinizeE` pointwise, so the
identity packaging theorems (`Packaging.lean`) are specializations of the
generic ones instead of parallel proofs.  The identity merge is
definitionally `ps`; `mergeSliceGE_identity` bridges its grouped form to it. -/

lemma toPre_inj : Function.Injective (toPre : EEntry Q → PreEntry Q) := by
  intro ⟨s₁, r₁⟩ ⟨s₂, r₂⟩ h
  simp only [toPre, PreEntry.mk.injEq] at h
  obtain ⟨hs, hr⟩ := h
  rw [Finset.coe_injective hs, hr]

lemma mergeSliceGE_identity [DecidableEq Q] (ps : ESlice Q) (k : ℕ) (G : List ℕ)
    (hne : 0 < ps.length) :
    mergeSliceGE ps (identityEMergeStrategy.choose ps k G hne) = ps := by
  rw [← List.map_inj_right toPre_inj]
  rw [mergeSlice_bridge_gen, identityEMergeSpec_toMergeSpec, mergeSlice_identity]

lemma mergeSliceGEOpt_identity [DecidableEq Q] (ps : ESlice Q) (k : ℕ) (G : List ℕ) :
    mergeSliceGEOpt ps k G identityEMergeStrategy = ps := by
  unfold mergeSliceGEOpt
  split
  · rename_i hne
    exact mergeSliceGE_identity ps k G hne
  · rename_i hne
    have h0 : ps = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
    rw [h0]

lemma nextSliceGE_identity [Fintype Q] [DecidableEq Q] (δ : Q → Symbol → Finset Q)
    (F : Finset Q) (ps : ESlice Q)
    (h : ∀ i : Fin ps.length, (ps.get i).r < ps.length) (x : Symbol) :
    nextSliceGE δ F identityEMergeStrategy ps h x = nextSliceE δ F ps h x := by
  unfold nextSliceGE nextSliceE
  dsimp only
  apply Prod.ext
  · apply Subtype.ext
    dsimp only
    rw [mergeSliceGEOpt_identity, mergeSliceE]
  · rfl

lemma dtrG_identity [Fintype Q] [DecidableEq Q] (δ : Q → Symbol → Finset Q)
    (F : Finset Q) (c : DState Q) (x : Symbol) :
    dtrG δ F identityEMergeStrategy c x = dtr δ F c x := by
  unfold dtrG dtr
  rw [nextSliceGE_identity]

lemma dprioG_identity [Fintype Q] [DecidableEq Q] (δ : Q → Symbol → Finset Q)
    (F : Finset Q) (c : DState Q) (x : Symbol) :
    dprioG δ F identityEMergeStrategy c x = dprio δ F c x := by
  unfold dprioG dprio
  rw [nextSliceGE_identity]

lemma determinizeG_identity [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (startSlice : ESlice Q)
    (hstart : ∀ i : Fin startSlice.length, (startSlice.get i).r < startSlice.length) :
    determinizeG nba identityEMergeStrategy startSlice hstart
      = determinizeE nba startSlice hstart := by
  unfold determinizeG determinizeE
  have ht : (fun c x => dtrG (succImage nba) (acceptE nba) identityEMergeStrategy c x)
      = (fun c x => dtr (succImage nba) (acceptE nba) c x) := by
    funext c x
    exact dtrG_identity (succImage nba) (acceptE nba) c x
  have hp : (fun c x => dprioG (succImage nba) (acceptE nba) identityEMergeStrategy c x)
      = (fun c x => dprio (succImage nba) (acceptE nba) c x) := by
    funext c x
    exact dprioG_identity (succImage nba) (acceptE nba) c x
  rw [ht, hp]

/-- **The generic transition spec:** the executable `determinizeG` transition
    computes the general pipeline `step → prune → merge (σE) → normalize`,
    with the abstract priority, where `σE` is the strategy's choice at the
    executable pruned slice (nonemptiness supplied by the caller). -/
theorem determinizeG_spec [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (σs : EMergeStrategy Q)
    (startSlice : ESlice Q)
    (hstart : ∀ i : Fin startSlice.length, (startSlice.get i).r < startSlice.length)
    (c : DState Q)
    (dec : ∀ s : Set Q, Decidable s.Nonempty)
    {nAbs : ℕ} (cAbs : Component Q nAbs)
    (hpool : nAbs = c.1.length)
    (hc : ComponentCorr cAbs (componentOfE c.1 c.2)) (x : Symbol)
    (hposE : 0 < (pruneE (stepE (succImage nba) (acceptE nba)
      (componentOfE c.1 c.2) x)).slice.length) :
    (determinizeG nba σs startSlice hstart).prio c x
        = (prune (step nba cAbs x) (dec := dec)).priority ∧
      ((determinizeG nba σs startSlice hstart).tr c x).1.map toPre
        = normalize (mergeSlice ((pruneE (stepE (succImage nba) (acceptE nba)
              (componentOfE c.1 c.2) x)).slice.map toPre)
            (σs.choose (pruneE (stepE (succImage nba) (acceptE nba)
                (componentOfE c.1 c.2) x)).slice
              (pruneE (stepE (succImage nba) (acceptE nba)
                (componentOfE c.1 c.2) x)).domRank (pruneE (stepE (succImage nba) (acceptE nba)
                (componentOfE c.1 c.2) x)).green hposE).toMergeSpec) := by
  have ht := transition_bridge_gen (succImage nba)
    (fun q x q' => mem_succImage nba q x q') (acceptE nba) (coe_acceptE nba)
    cAbs (componentOfE c.1 c.2) hc hpool x dec
    (σs.choose (pruneE (stepE (succImage nba) (acceptE nba)
      (componentOfE c.1 c.2) x)).slice
      (pruneE (stepE (succImage nba) (acceptE nba)
        (componentOfE c.1 c.2) x)).domRank (pruneE (stepE (succImage nba) (acceptE nba)
        (componentOfE c.1 c.2) x)).green hposE)
  constructor
  · change (nextSliceGE (succImage nba) (acceptE nba) σs c.1 c.2 x).2
      = (prune (step nba cAbs x) (dec := dec)).priority
    rw [nextSliceGE]
    dsimp only
    exact ht.2
  · change ((nextSliceGE (succImage nba) (acceptE nba) σs c.1 c.2 x).1.1.map toPre)
      = normalize (mergeSlice ((pruneE (stepE (succImage nba) (acceptE nba)
            (componentOfE c.1 c.2) x)).slice.map toPre)
          (σs.choose (pruneE (stepE (succImage nba) (acceptE nba)
              (componentOfE c.1 c.2) x)).slice
            (pruneE (stepE (succImage nba) (acceptE nba)
              (componentOfE c.1 c.2) x)).domRank
            (pruneE (stepE (succImage nba) (acceptE nba)
              (componentOfE c.1 c.2) x)).green hposE).toMergeSpec)
    rw [nextSliceGE]
    dsimp only
    simp only [mergeSliceGEOpt, dite_eq_left hposE]
    exact ht.1

/-! ### The executable Safra strategy on the worked example

The example's pruned slice is `[({2},6),({1},2),({3},1),({5},5),({4},3),({0},0)]`
with green `{1,5}` and dominating rank `1`.  The green ranks span one subtree
over the first three positions, so they form one group and the rest are
singletons. -/

/-- The Safra group labels on the example: one group of three, then
    singletons. -/
theorem ex_safra_grp :
    (List.finRange (pruneE (stepE exδ exF exInit ())).slice.length).map
        (fun i => safraGrpE (pruneE (stepE exδ exF exInit ())).slice
          (pruneE (stepE exδ exF exInit ())).domRank
          (pruneE (stepE exδ exF exInit ())).green i) = [0, 0, 0, 1, 2, 3] := by
  decide

/-- The Safra merge of the example: the first three positions merge into
    one group, the rest stay singletons. -/
theorem ex_safra_merge :
    (mergeSliceGE (pruneE (stepE exδ exF exInit ())).slice
        (safraEMergeSpec (pruneE (stepE exδ exF exInit ())).slice
          (pruneE (stepE exδ exF exInit ())).domRank
          (pruneE (stepE exδ exF exInit ())).green (by decide))).map
        (fun e => (e.s, e.r))
      = [({2, 1, 3}, 1), ({5}, 5), ({4}, 3), ({0}, 0)] := by
  decide

end LeanNbadet.Determinize.Exec
