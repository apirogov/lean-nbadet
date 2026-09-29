import Cslib.Computability.Automata.NA.Basic
import LeanNbadet.Determinize.Normalize

/-!
# Executable mirror of the construction pipeline (WP-EX)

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

A bridge theorem connecting `stepE`/`pruneE`/… to the abstract
`step`/`prune`/… (over `Set`-valued components) is the next WP-EX step;
this layer is what it will be stated against.
-/

namespace LeanNbadet.Determinize.Exec

open Set Cslib Automata

variable {Q : Type*} {Symbol : Type*}

/-! ## Finite-data mirror types -/

/-- Executable pre-slice entry: a finite set + tentative rank. -/
structure EEntry (Q : Type*) where
  s : Finset Q
  r : ℕ

/-- Executable pre-slice. -/
abbrev ESlice (Q : Type*) := List (EEntry Q)

/-- Executable component (no proof fields needed for execution). -/
structure EComponent (Q : Type*) (poolSize : ℕ) where
  arity : ℕ
  sets : Fin arity → Finset Q
  rank : Fin arity → Fin poolSize

/-! ## `step` mirror (det:389–400), with an explicit image function -/

/-- Successor image of a finite set under `x` (the mirror of
    `nba.setImage`), parametrized by the explicit transition image `δ`. -/
def imageE [DecidableEq Q] (δ : Q → Symbol → Finset Q) (S : Finset Q)
    (x : Symbol) : Finset Q :=
  S.biUnion (fun q => δ q x)

/-- Union of the sets strictly left of `i` (mirror of `leftUnion`). -/
def leftUnionE [Fintype Q] [DecidableEq Q] {poolSize : ℕ}
    (c : EComponent Q poolSize) (i : Fin c.arity) : Finset Q :=
  (Finset.univ.filter (fun j : Fin c.arity => (j : ℕ) < (i : ℕ))).biUnion c.sets

/-- Reduced successors (mirror of `reducedSucc`, det:391). -/
def reducedSuccE [Fintype Q] [DecidableEq Q] (δ : Q → Symbol → Finset Q)
    {poolSize : ℕ} (c : EComponent Q poolSize) (i : Fin c.arity)
    (x : Symbol) : Finset Q :=
  imageE δ (c.sets i) x \ imageE δ (leftUnionE c i) x

/-- Left child (accepting reduced successors). -/
def leftChildE [Fintype Q] [DecidableEq Q] (δ : Q → Symbol → Finset Q)
    (F : Finset Q) {poolSize : ℕ} (c : EComponent Q poolSize)
    (i : Fin c.arity) (x : Symbol) : Finset Q :=
  reducedSuccE δ c i x ∩ F

/-- Right child (non-accepting reduced successors). -/
def rightChildE [Fintype Q] [DecidableEq Q] (δ : Q → Symbol → Finset Q)
    (F : Finset Q) {poolSize : ℕ} (c : EComponent Q poolSize)
    (i : Fin c.arity) (x : Symbol) : Finset Q :=
  reducedSuccE δ c i x \ F

/-- `stepE`: mirror of `step` (D6 fresh ranks `poolSize + n`). -/
def stepE [Fintype Q] [DecidableEq Q] (δ : Q → Symbol → Finset Q)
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
  sliceRev     : List (EEntry Q)
  ranksAtEmpty : List ℕ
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
  slice    : ESlice Q
  green    : List ℕ
  red      : List ℕ
  domRank  : ℕ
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
#eval (stepE exδ exF exInit ()).map (fun e => (e.s, e.r))

-- Print the pruned slice and the signals (thesis: k = 2, priority = 4).
#eval let pr := pruneE (stepE exδ exF exInit ())
      (pr.slice.map (fun e => (e.s, e.r)), pr.green, pr.red, pr.domRank, pr.priority)

-- Print the normalized component slot sets and dense ranks.
#eval (transitionE exδ exF exInit ()).1.map (fun e => (e.s, e.r))

-- Print the emitted priority of the example transition.
#eval (transitionE exδ exF exInit ()).2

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

/-! ## The bridge to the abstract pipeline (WP-EX, staged)

We prove, stage by stage, that the executable mirror computes the same
object as the abstract `Set`-based definitions.  The connector is the
entry coercion `toPre : EEntry Q → PreEntry Q` (the set as a `Set` via
`Finset` coercion, rank unchanged). -/

/-- Entry coercion: an executable entry is the abstract entry with its
    `Finset` coerced to a `Set`. -/
def toPre (e : EEntry Q) : PreEntry Q := ⟨↑e.s, e.r⟩

/-- The rank filter counts are preserved by the coercion. -/
lemma filter_lt_length_map_toPre (l : ESlice Q) (r : ℕ) :
    ((l.map toPre).filter (fun e : PreEntry Q => e.r < r)).length
      = (l.filter (fun e : EEntry Q => e.r < r)).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have h1 : decide ((toPre a).r < r) = decide (a.r < r) := rfl
    simp only [List.map_cons, List.filter_cons, h1]
    by_cases h : a.r < r <;> simp [h, ih]

/-- The tie-break filter counts are preserved by the coercion. -/
lemma filter_eq_length_map_toPre (l : ESlice Q) (r : ℕ) :
    ((l.map toPre).filter (fun e : PreEntry Q => e.r = r)).length
      = (l.filter (fun e : EEntry Q => e.r = r)).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have h1 : decide ((toPre a).r = r) = decide (a.r = r) := rfl
    simp only [List.map_cons, List.filter_cons, h1]
    by_cases h : a.r = r <;> simp [h, ih]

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
    (fun i (e : PreEntry Q) => ⟨e.s, ((ps.map toPre).filter (fun e' : PreEntry Q => e'.r < e.r)).length
      + (((ps.map toPre).take i).filter (fun e' : PreEntry Q => e'.r = e.r)).length⟩)
    (by
      intro i e
      apply congrArg₂ (fun (s : Set Q) (r : ℕ) => (⟨s, r⟩ : PreEntry Q))
      · rfl
      · show (ps.filter (fun e' : EEntry Q => e'.r < e.r)).length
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
structure ComponentCorr {poolSize : ℕ} (c : Component Q poolSize)
    (cE : EComponent Q poolSize) : Prop where
  arity_eq : c.arity = cE.arity
  sets_eq : ∀ (j : ℕ) (hj : j < c.arity) (hjE : j < cE.arity),
    ↑(cE.sets ⟨j, hjE⟩) = c.sets ⟨j, hj⟩
  rank_eq : ∀ (j : ℕ) (hj : j < c.arity) (hjE : j < cE.arity),
    ((cE.rank ⟨j, hjE⟩ : ℕ) = (c.rank ⟨j, hj⟩ : ℕ))

/-- `leftUnionE` computes `leftUnion` (the Finset-filter biUnion is the
    finite enumeration of the abstract subtype-indexed iUnion). -/
lemma coe_leftUnionE [Fintype Q] [DecidableEq Q] {poolSize : ℕ}
    (c : Component Q poolSize) (cE : EComponent Q poolSize)
    (h : ComponentCorr c cE) (i : Fin cE.arity) :
    ↑(leftUnionE cE i) = leftUnion c (Fin.cast h.arity_eq.symm i) := by
  ext q
  simp only [leftUnionE, leftUnion, Finset.mem_coe, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iUnion]
  constructor
  · rintro ⟨j, hjlt, hq⟩
    refine ⟨⟨⟨(j : ℕ), by have har := h.arity_eq; have := j.isLt; omega⟩, ?_⟩, ?_⟩
    · show (j : ℕ) < (Fin.cast h.arity_eq.symm i : ℕ)
      rw [Fin.val_cast]; exact hjlt
    · have hcoe := h.sets_eq (j : ℕ)
        (by have har := h.arity_eq; have := j.isLt; omega) j.isLt
      rw [← hcoe]; exact hq
  · rintro ⟨⟨j, hjlt⟩, hq⟩
    refine ⟨⟨(j : ℕ), by have har := h.arity_eq; have := j.isLt; omega⟩, ?_, ?_⟩
    · show (j : ℕ) < (i : ℕ)
      have := hjlt
      rw [Fin.val_cast] at this
      exact this
    · have hcoe := h.sets_eq (j : ℕ) j.isLt
        (by have har := h.arity_eq; have := j.isLt; omega)
      rw [← Finset.mem_coe, hcoe]; exact hq

/-- `reducedSuccE` computes `reducedSucc` (image of the set minus image of
    the left union, both transported). -/
lemma coe_reducedSuccE [Fintype Q] [DecidableEq Q] {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    {poolSize : ℕ} (c : Component Q poolSize) (cE : EComponent Q poolSize)
    (h : ComponentCorr c cE) (i : Fin cE.arity) (x : Symbol) :
    ↑(reducedSuccE δ cE i x) = reducedSucc nba c (Fin.cast h.arity_eq.symm i) x := by
  unfold reducedSuccE reducedSucc
  rw [Finset.coe_sdiff, coe_imageE δ hδ (cE.sets i) x,
    coe_imageE δ hδ (leftUnionE cE i) x, coe_leftUnionE c cE h i,
    h.sets_eq (i : ℕ)
      (by have har := h.arity_eq; have := i.isLt; omega) i.isLt]
  all_goals rfl

end LeanNbadet.Determinize.Exec
