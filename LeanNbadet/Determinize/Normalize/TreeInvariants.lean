/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Normalize.Ranks

/-!
# `pruneWalk` and `step` invariants

## Contents
- `pruneWalk` floor/split/survival facts and the survivor/absorber lemmas.
- Rank nodup/injectivity for pruned slices (`ranks_injective_of_map_nodup`,
  `prune_ranks_nodup`).
- `step` shape facts (`step_pairwise_disjoint`, `step_rank_eq_of_set_eq`,
  `step_length`, the `leftChild`/`rightChild` entry lemmas) and
  `filter_count_mono`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- **pruneWalk rank floor (≥k seam foundation):** if `B` bounds the held
    entry's rank, every trailing rank, and every rank in the remaining list,
    then every entry the walk emits (beyond what was already in `acc`) has
    rank `≥ B`. This is the mechanism behind "consolidation can only absorb
    ranks from the window" (det:1476–1478). -/
lemma pruneWalk_floor (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
    (acc : PruneWalkResult Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (B : ℕ)
    (hB_held : ∀ e, held = some e → B ≤ e.r)
    (hB_tr : ∀ x ∈ tr, B ≤ x)
    (hB_l : ∀ e ∈ l, B ≤ e.r) :
    ∀ x ∈ (pruneWalk l held tr acc).sliceRev, x ∈ acc.sliceRev ∨ B ≤ x.r := by
  induction l generalizing held tr acc with
  | nil =>
    intro x hx
    cases held with
    | none => exact Or.inl hx
    | some e =>
      simp only [pruneWalk, List.mem_cons] at hx
      rcases hx with hxE | hx_acc
      · right
        subst hxE
        refine List.minD_ge (e.r :: tr) e.r (hB_held e rfl) ?_
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy_tr
        · exact hB_held e rfl
        · exact hB_tr y hy_tr
      · exact Or.inl hx_acc
  | cons e rest ih =>
    intro x hx
    by_cases hne : e.s.Nonempty
    · cases held with
      | none =>
        -- Hold e; acc.sliceRev unchanged.
        have hB_e : B ≤ e.r := hB_l e (List.mem_cons_self ..)
        have hstep : pruneWalk (e :: rest) none tr acc =
            pruneWalk rest (some e) []
              {acc with imgAlphaHat := e.r :: acc.imgAlphaHat} := by
          simp only [pruneWalk, ite_eq_left hne]
        have h_key := ih (some e) []
          {acc with imgAlphaHat := e.r :: acc.imgAlphaHat}
          (fun f hf => by injection hf with h; subst h; exact hB_e) (by simp)
          (fun f hf => hB_l f (List.mem_cons_of_mem e hf))
        rw [hstep] at hx
        exact h_key x hx
      | some h =>
        -- Emit h with consolidated rank, then hold e.
        have hB_h : B ≤ h.r := hB_held h rfl
        have hB_e : B ≤ e.r := hB_l e (List.mem_cons_self ..)
        have hstep : pruneWalk (e :: rest) (some h) tr acc =
            pruneWalk rest (some e) []
              {acc with sliceRev := ⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev,
                        imgAlphaHat := e.r :: acc.imgAlphaHat} := by
          simp only [pruneWalk, ite_eq_left hne]
        have h_key := ih (some e) []
          {acc with sliceRev := ⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev,
                    imgAlphaHat := e.r :: acc.imgAlphaHat}
          (fun f hf => by injection hf with h'; subst h'; exact hB_e) (by simp)
          (fun f hf => hB_l f (List.mem_cons_of_mem e hf))
        rw [hstep] at hx
        rcases h_key x hx with hmem | hge
        · have hmem' : x ∈ ⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev := hmem
          simp only [List.mem_cons] at hmem'
          rcases hmem' with hxE | hx_acc
          · right
            subst hxE
            refine List.minD_ge (h.r :: tr) h.r hB_h ?_
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy_tr
            · exact hB_h
            · exact hB_tr y hy_tr
          · exact Or.inl hx_acc
        · exact Or.inr hge
    · -- Empty: record rank, keep holding.
      have hB_e : B ≤ e.r := hB_l e (List.mem_cons_self ..)
      have hstep : pruneWalk (e :: rest) held tr acc =
          pruneWalk rest held (e.r :: tr)
            {acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                      imgAlphaHat := e.r :: acc.imgAlphaHat} := by
        simp only [pruneWalk, ite_eq_right hne]
      have h_key := ih held (e.r :: tr)
        {acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                  imgAlphaHat := e.r :: acc.imgAlphaHat}
        hB_held
        (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy_tr
          · exact hB_e
          · exact hB_tr y hy_tr)
        (fun f hf => hB_l f (List.mem_cons_of_mem e hf))
      rw [hstep] at hx
      exact h_key x hx


/-- **pruneWalk snoc split:** if the list ends with a nonempty entry `e`
    (before the tail `b`), then processing `as ++ [e] ++ b` from
    `(held, tr, acc)` equals processing `b` from `(some e, [], acc')` — the
    held is exactly `e` and the trailing buffer is reset. This scopes
    `pruneWalk_floor` to a window (split at the nonempty boundary entries). -/
lemma pruneWalk_snoc_split (as : PreSlice Q) (e : PreEntry Q) (b : PreSlice Q)
    (held : Option (PreEntry Q)) (tr : List ℕ) (acc : PruneWalkResult Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hne : e.s.Nonempty) :
    ∃ acc' : PruneWalkResult Q,
      pruneWalk (as ++ [e] ++ b) held tr acc = pruneWalk b (some e) [] acc' := by
  induction as generalizing held tr acc with
  | nil =>
    rw [List.nil_append, List.cons_append]
    simp only [pruneWalk, ite_eq_left hne]
    cases held with
    | none => exact ⟨{acc with imgAlphaHat := e.r :: acc.imgAlphaHat}, rfl⟩
    | some f =>
      exact ⟨{acc with sliceRev := ⟨f.s, List.minD f.r (f.r :: tr)⟩ :: acc.sliceRev,
                        imgAlphaHat := e.r :: acc.imgAlphaHat}, rfl⟩
  | cons g rest ih =>
    rw [List.cons_append]
    by_cases hgne : g.s.Nonempty
    · cases held with
      | none =>
        have hstep : pruneWalk (g :: (rest ++ [e] ++ b)) none tr acc =
            pruneWalk (rest ++ [e] ++ b) (some g) []
              {acc with imgAlphaHat := g.r :: acc.imgAlphaHat} := by
          simp only [pruneWalk, ite_eq_left hgne]
        obtain ⟨acc', hEq⟩ := ih (some g) []
          {acc with imgAlphaHat := g.r :: acc.imgAlphaHat}
        exact ⟨acc', hstep.trans hEq⟩
      | some f =>
        have hstep : pruneWalk (g :: (rest ++ [e] ++ b)) (some f) tr acc =
            pruneWalk (rest ++ [e] ++ b) (some g) []
              {acc with sliceRev := ⟨f.s, List.minD f.r (f.r :: tr)⟩ :: acc.sliceRev,
                        imgAlphaHat := g.r :: acc.imgAlphaHat} := by
          simp only [pruneWalk, ite_eq_left hgne]
        obtain ⟨acc', hEq⟩ := ih (some g) []
          {acc with sliceRev := ⟨f.s, List.minD f.r (f.r :: tr)⟩ :: acc.sliceRev,
                    imgAlphaHat := g.r :: acc.imgAlphaHat}
        exact ⟨acc', hstep.trans hEq⟩
    · have hstep : pruneWalk (g :: (rest ++ [e] ++ b)) held tr acc =
          pruneWalk (rest ++ [e] ++ b) held (g.r :: tr)
            {acc with ranksAtEmpty := g.r :: acc.ranksAtEmpty,
                      imgAlphaHat := g.r :: acc.imgAlphaHat} := by
        simp only [pruneWalk, ite_eq_right hgne]
      obtain ⟨acc', hEq⟩ := ih held (g.r :: tr)
        {acc with ranksAtEmpty := g.r :: acc.ranksAtEmpty,
                  imgAlphaHat := g.r :: acc.imgAlphaHat}
      exact ⟨acc', hstep.trans hEq⟩



/-- **Position monotonicity:** the pruned-slice position formula
    `#(nonempty in ps.take i)` is monotone nondecreasing in `i`. Used (with
    `prune_slice_getElem_of_nonempty` + set injectivity) to translate between
    pruned-slice slots and step-slice indices. -/
lemma filter_nonempty_position_mono (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (i j : ℕ) (hij : i ≤ j) :
    ((ps.take i).filter (·.s.Nonempty)).length ≤
      ((ps.take j).filter (·.s.Nonempty)).length := by
  have hsub : (ps.take i).Sublist (ps.take j) := by
    have h1 : ps.take i = (ps.take j).take i := by
      rw [List.take_take]; congr 1; omega
    exact h1 ▸ List.take_sublist i (ps.take j)
  have hfil : ((ps.take i).filter (·.s.Nonempty)).Sublist
      ((ps.take j).filter (·.s.Nonempty)) :=
    List.Sublist.filter (p := fun e => e.s.Nonempty) hsub
  exact hfil.length_le

/-- One `pruneWalk` step over a nonempty head with a held entry: the held
    entry is emitted with its consolidated rank and the head becomes held. -/
lemma pruneWalk_cons_held_eq (f : PreEntry Q) (rest : PreSlice Q)
    (h : PreEntry Q) (T : List ℕ) (acc : PruneWalkResult Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hne : f.s.Nonempty) :
    pruneWalk (f :: rest) (some h) T acc =
      pruneWalk rest (some f) []
        {acc with sliceRev := ⟨h.s, List.minD h.r (h.r :: T)⟩ :: acc.sliceRev,
                  imgAlphaHat := f.r :: acc.imgAlphaHat} := by
  simp only [pruneWalk, ite_eq_left hne]

/-- **pruneWalk preserves the accumulator:** entries already in `acc.sliceRev`
    are carried through to the output (the walk only ever prepends to
    `sliceRev`). -/
lemma pruneWalk_preserve (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
    (acc : PruneWalkResult Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    ∀ _x ∈ acc.sliceRev, _x ∈ (pruneWalk l held tr acc).sliceRev :=
  fun _ hx => sliceRev_subset_pruneWalk l held tr acc hx
/-- **pruneWalk over an all-empty chunk:** walking empties preserves the held
    entry, accumulates their ranks into the trailing buffer, and leaves the
    accumulated `sliceRev` intact. -/
lemma pruneWalk_empties (em : PreSlice Q) (b : PreSlice Q) (h : PreEntry Q)
    (T : List ℕ) (acc : PruneWalkResult Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h_em : ∀ g ∈ em, ¬ g.s.Nonempty) :
    ∃ T' : List ℕ, ∃ acc' : PruneWalkResult Q,
      pruneWalk (em ++ b) (some h) T acc = pruneWalk b (some h) T' acc' ∧
      (∀ _x ∈ T', _x ∈ T ∨ ∃ g ∈ em, g.r = _x) ∧
      (∀ _x ∈ acc.sliceRev, _x ∈ acc'.sliceRev) :=
  ⟨(em.map (·.r)).reverse ++ T,
   { acc with ranksAtEmpty := (em.map (·.r)).reverse ++ acc.ranksAtEmpty,
              imgAlphaHat := (em.map (·.r)).reverse ++ acc.imgAlphaHat },
   pruneWalk_empties_fold h em b T acc h_em,
   fun _ hx => (List.mem_append.mp hx).elim
     (fun hm => Or.inr (List.mem_map.mp (List.mem_reverse.mp hm)))
     Or.inl,
   fun _ hx => hx⟩
/-- **First nonempty entry after an index** (used to locate the emission
    point of a held entry): if `ps[N]` is nonempty and `i₀ < N`, then there is
    a first nonempty index `j` in `(i₀, N]`. -/
lemma exists_first_nonempty_after (ps : PreSlice Q)
        (d i₀ N : ℕ) (hEq : i₀ + d = N) (hi₀N : i₀ < N) (hN : N < ps.length)
    (hneN : ((ps[N]'hN).s.Nonempty)) :
    ∃ j, i₀ < j ∧ j ≤ N ∧ (∃ hj : j < ps.length, ((ps[j]'hj).s.Nonempty)) ∧
      (∀ k, i₀ < k → k < j → ∀ hk : k < ps.length,
        ¬ ((ps[k]'hk).s.Nonempty)) := by
  classical
  revert hN hneN
  induction d generalizing i₀ with
  | zero =>
    intro hN hneN
    omega
  | succ d ih =>
    intro hN hneN
    have hlen_next : i₀ + 1 < ps.length := by omega
    by_cases hnext : ((ps[i₀ + 1]'hlen_next).s.Nonempty)
    · refine ⟨i₀ + 1, by omega, by omega, ⟨hlen_next, hnext⟩, ?_⟩
      intro k hk₁ hk₂ hk
      exact absurd hk₂ (by omega)
    · have hEq' : (i₀ + 1) + d = N := by omega
      have hnextN : ((ps[N]'hN).s.Nonempty) := hneN
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · have hNe : i₀ + 1 = N := by omega
        have hcontra : ((ps[i₀ + 1]'hlen_next).s.Nonempty) := by
          have hEqEntry : ((ps[(i₀ + 1 : ℕ)]'hlen_next) : PreEntry Q) =
              ((ps[N]'hN) : PreEntry Q) :=
            congrArg (fun i => ps.get (i : Fin ps.length)) (Fin.ext hNe)
          rw [hEqEntry]
          exact hneN
        exact absurd hcontra hnext
      · have hlt : i₀ + 1 < N := by omega
        have hind := ih (i₀ + 1) hEq' hlt hN hnextN
        obtain ⟨j, hj₁, hj₂, hj₃, hj₄⟩ := hind
        obtain ⟨hj, hne_j⟩ := hj₃
        refine ⟨j, by omega, hj₂, ⟨hj, hne_j⟩, ?_⟩
        intro k hk₁ hk₂ hk
        have hle : i₀ + 1 ≤ k := by omega
        rcases Nat.eq_or_lt_of_le hle with hke | hkg
        · subst hke; exact hnext
        · exact hj₄ k hkg hk₂ hk

lemma pruneWalk_held_survives_rank_le_trailing (ps : PreSlice Q)
    (h : PreEntry Q) (trailing : List ℕ) (acc : PruneWalkResult Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (_hne : h.s.Nonempty) (r₀ : ℕ) (hr₀ : r₀ ∈ trailing) :
    ∃ e' ∈ (pruneWalk ps (some h) trailing acc).sliceRev,
      e'.s = h.s ∧ e'.r ≤ r₀ := by
  -- Membership preservation: entries already in acc.sliceRev stay in the result.
  have h_preserve : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q) (x : PreEntry Q),
      x ∈ ac.sliceRev → x ∈ (pruneWalk l held tr ac).sliceRev :=
    fun l held tr ac x hx => sliceRev_subset_pruneWalk l held tr ac hx
  -- The consolidated rank `min(h.r :: trailing)` is `≤ r₀` whenever `r₀ ∈ trailing`.
  have hminD_le : ∀ (tr : List ℕ), r₀ ∈ tr → (h.r :: tr).minD h.r ≤ r₀ := by
    intro tr hr
    change List.foldl (fun a b => if a ≤ b then a else b) h.r tr ≤ r₀
    exact List.foldl_min_le_of_mem _ _ _ hr
  induction ps generalizing trailing acc with
  | nil =>
    simp only [pruneWalk]
    refine ⟨⟨h.s, (h.r :: trailing).minD h.r⟩, List.mem_cons_self, rfl, hminD_le _ hr₀⟩
  | cons hd tl ih =>
    simp only [pruneWalk]
    by_cases hhd : hd.s.Nonempty
    · -- hd non-empty: emit h with consolidated rank, hold hd.
      simp only [↓ite_eq_left hhd]
      refine ⟨⟨h.s, (h.r :: trailing).minD h.r⟩,
        h_preserve tl (some hd) []
          { acc with sliceRev := ⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev,
                     imgAlphaHat := hd.r :: acc.imgAlphaHat }
          ⟨h.s, (h.r :: trailing).minD h.r⟩ List.mem_cons_self,
        rfl, hminD_le _ hr₀⟩
    · -- hd empty: trailing grows, recurse.
      simp only [↓ite_eq_right hhd]
      exact ih (hd.r :: trailing)
        { acc with ranksAtEmpty := hd.r :: acc.ranksAtEmpty,
                   imgAlphaHat := hd.r :: acc.imgAlphaHat }
        (List.mem_cons_of_mem _ hr₀)



/-- **The general-prefix absorber**: a nonempty entry `h` preceded by an
    arbitrary prefix `l₁` and followed by a block of empties (one of which has
    rank `r₀`) emits a survivor of `h`'s set with pruned rank `≤ r₀`, from any
    incoming walk state. Both held-cases reset `tr` to `[]` when `h` is
    processed (it is nonempty), so the fold plus the held-survivor lemma fire. -/
lemma pruneWalk_survivor_before_empties_gen (l₁ : PreSlice Q) (h : PreEntry Q)
    (empties rest : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
    (acc : PruneWalkResult Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hne : h.s.Nonempty) (r₀ : ℕ)
    (h_empty : ∀ e ∈ empties, ¬ e.s.Nonempty)
    (hr₀ : r₀ ∈ empties.map (·.r)) :
    ∃ s ∈ (pruneWalk (l₁ ++ h :: empties ++ rest) held tr acc).sliceRev,
      s.s = h.s ∧ s.r ≤ r₀ := by
  induction l₁ generalizing held tr acc with
  | nil =>
    rw [List.nil_append]
    cases held with
    | none =>
      rw [List.cons_append]
      have hstep : pruneWalk (h :: (empties ++ rest)) none tr acc =
          pruneWalk (empties ++ rest) (some h) []
            { acc with imgAlphaHat := h.r :: acc.imgAlphaHat } := by
        rw [pruneWalk.eq_3]
        rw [ite_eq_left hne]
      rw [hstep, pruneWalk_empties_fold h empties rest []
        { acc with imgAlphaHat := h.r :: acc.imgAlphaHat } h_empty]
      have hmem_r0 : r₀ ∈ (empties.map (·.r)).reverse ++ [] := by
        simpa using List.mem_reverse.mpr hr₀
      obtain ⟨e', he'mem, he's, he'r⟩ :=
        pruneWalk_held_survives_rank_le_trailing rest h
          ((empties.map (·.r)).reverse ++ [])
          { { acc with imgAlphaHat := h.r :: acc.imgAlphaHat } with ranksAtEmpty :=
              (empties.map (·.r)).reverse ++
              ({ acc with imgAlphaHat := h.r :: acc.imgAlphaHat }).ranksAtEmpty, imgAlphaHat :=
              (empties.map (·.r)).reverse ++
              ({ acc with imgAlphaHat := h.r :: acc.imgAlphaHat }).imgAlphaHat }
          hne r₀ hmem_r0
      exact ⟨e', he'mem, he's, he'r⟩
    | some g =>
      rw [List.cons_append]
      have hstep : pruneWalk (h :: (empties ++ rest)) (some g) tr acc =
          pruneWalk (empties ++ rest) (some h) []
            { acc with sliceRev := ⟨g.s, List.minD g.r (g.r :: tr)⟩ :: acc.sliceRev,
                       imgAlphaHat := h.r :: acc.imgAlphaHat } := by
        rw [pruneWalk.eq_4]
        rw [ite_eq_left hne]
      rw [hstep, pruneWalk_empties_fold h empties rest []
        { acc with sliceRev := ⟨g.s, List.minD g.r (g.r :: tr)⟩ :: acc.sliceRev,
                   imgAlphaHat := h.r :: acc.imgAlphaHat } h_empty]
      have hmem_r0 : r₀ ∈ (empties.map (·.r)).reverse ++ [] := by
        simpa using List.mem_reverse.mpr hr₀
      set accg : PruneWalkResult Q := { acc with
        sliceRev := ⟨g.s, List.minD g.r (g.r :: tr)⟩ :: acc.sliceRev,
        imgAlphaHat := h.r :: acc.imgAlphaHat } with haccg
      obtain ⟨e', he'mem, he's, he'r⟩ :=
        pruneWalk_held_survives_rank_le_trailing rest h
          ((empties.map (·.r)).reverse ++ [])
          { accg with ranksAtEmpty := (empties.map (·.r)).reverse ++ accg.ranksAtEmpty, imgAlphaHat
              := (empties.map (·.r)).reverse ++ accg.imgAlphaHat }
          hne r₀ hmem_r0
      exact ⟨e', he'mem, he's, he'r⟩
  | cons hd tl ih =>
    simp only [List.cons_append]
    by_cases hhd : hd.s.Nonempty
    · cases held with
      | none =>
        have hstep : pruneWalk (hd :: ((tl ++ h :: empties) ++ rest)) none tr acc =
            pruneWalk ((tl ++ h :: empties) ++ rest) (some hd) []
              { acc with imgAlphaHat := hd.r :: acc.imgAlphaHat } := by
          rw [pruneWalk.eq_3]
          rw [ite_eq_left hhd]
        rw [hstep]
        obtain ⟨s, hs, hset, hr⟩ := ih (some hd) []
          { acc with imgAlphaHat := hd.r :: acc.imgAlphaHat }
        exact ⟨s, hs, hset, hr⟩
      | some g =>
        have hstep : pruneWalk (hd :: ((tl ++ h :: empties) ++ rest)) (some g) tr acc =
            pruneWalk ((tl ++ h :: empties) ++ rest) (some hd) []
              { acc with sliceRev := ⟨g.s, List.minD g.r (g.r :: tr)⟩ :: acc.sliceRev,
                         imgAlphaHat := hd.r :: acc.imgAlphaHat } := by
          rw [pruneWalk.eq_4]
          rw [ite_eq_left hhd]
        rw [hstep]
        obtain ⟨s, hs, hset, hr⟩ := ih (some hd) []
          { acc with sliceRev := ⟨g.s, List.minD g.r (g.r :: tr)⟩ :: acc.sliceRev,
                     imgAlphaHat := hd.r :: acc.imgAlphaHat }
        exact ⟨s, hs, hset, hr⟩
    · cases held with
      | none =>
        have hstep : pruneWalk (hd :: ((tl ++ h :: empties) ++ rest)) none tr acc =
            pruneWalk ((tl ++ h :: empties) ++ rest) none (hd.r :: tr)
              { acc with ranksAtEmpty := hd.r :: acc.ranksAtEmpty,
                         imgAlphaHat := hd.r :: acc.imgAlphaHat } := by
          rw [pruneWalk.eq_3]
          rw [ite_eq_right hhd]
        rw [hstep]
        obtain ⟨s, hs, hset, hr⟩ := ih none (hd.r :: tr)
          { acc with ranksAtEmpty := hd.r :: acc.ranksAtEmpty,
                     imgAlphaHat := hd.r :: acc.imgAlphaHat }
        exact ⟨s, hs, hset, hr⟩
      | some g =>
        have hstep : pruneWalk (hd :: ((tl ++ h :: empties) ++ rest)) (some g) tr acc =
            pruneWalk ((tl ++ h :: empties) ++ rest) (some g) (hd.r :: tr)
              { acc with ranksAtEmpty := hd.r :: acc.ranksAtEmpty,
                         imgAlphaHat := hd.r :: acc.imgAlphaHat } := by
          rw [pruneWalk.eq_4]
          rw [ite_eq_right hhd]
        rw [hstep]
        obtain ⟨s, hs, hset, hr⟩ := ih (some g) (hd.r :: tr)
          { acc with ranksAtEmpty := hd.r :: acc.ranksAtEmpty,
                     imgAlphaHat := hd.r :: acc.imgAlphaHat }
        exact ⟨s, hs, hset, hr⟩

/-- **The rank-k absorber at indices** (k-never-red positional engine): if a
    nonempty entry sits at index `p`, an empty entry sits at index `j > p`, and
    every entry strictly between them is empty, then the prune emits a survivor
    of the index-`p` entry's set with pruned rank `≤` the index-`j` entry's rank
    — the held `p`-entry absorbs the `j`-entry's rank into its trailing block. -/
lemma prune_survivor_le_of_empty_between (L : PreSlice Q) (p j : ℕ)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hp : p < L.length) (hj : j < L.length) (hpj : p < j)
    (h_star : (L[p]'hp).s.Nonempty)
    (h_k_empty : ¬ (L[j]'hj).s.Nonempty)
    (h_between : ∀ m, p < m → m < j → ∀ (hm : m < L.length),
      ¬ (L[m]'hm).s.Nonempty) :
    ∃ s ∈ (pruneWalk L none [] (⟨[], [], []⟩ : PruneWalkResult Q)).sliceRev,
      s.s = (L[p]'hp).s ∧ s.r ≤ (L[j]'hj).r := by
  have hp1 : p + 1 ≤ j := by omega
  -- every entry of the between-block is empty
  have h_take_empty : ∀ f ∈ (L.drop (p + 1)).take (j - p - 1), ¬ f.s.Nonempty := by
    intro f hf
    obtain ⟨i, hi_len, hfi⟩ := List.mem_iff_getElem.mp hf
    have hlen : i < j - p - 1 := by
      rw [List.length_take] at hi_len
      omega
    have h1 : ((L.drop (p + 1)).take (j - p - 1))[i]'hi_len
        = (L.drop (p + 1))[i]'(by rw [List.length_drop]; omega) := by
      rw [List.getElem_take]
    have h2 : (L.drop (p + 1))[i]'(by rw [List.length_drop]; omega)
        = (L[p + 1 + i]'(by omega : p + 1 + i < L.length)) := by
      rw [List.getElem_drop]
    rw [← hfi, h1, h2]
    exact h_between (p + 1 + i) (by omega) (by omega) (by omega)
  -- the full decomposition: L = take p ++ L[p] :: (take-block ++ [L[j]] ++ drop (j + 1))
  have h2 : L.drop p = (L[p]'hp) :: L.drop (p + 1) :=
    List.drop_eq_getElem_cons hp
  have hd_drop' : p + 1 + (j - p - 1) = j := by omega
  have h3 : (L.drop (p + 1)).take (j - p - 1) ++ L.drop j = L.drop (p + 1) := by
    refine Eq.trans ?_ (List.take_append_drop (j - p - 1) (L.drop (p + 1)))
    rw [List.drop_drop, hd_drop']
  have h4 : L.drop j = (L[j]'hj) :: L.drop (j + 1) :=
    List.drop_eq_getElem_cons hj
  have h2 : L.drop p = (L[p]'hp) :: L.drop (p + 1) :=
    List.drop_eq_getElem_cons hp
  have hd_drop' : p + 1 + (j - p - 1) = j := by omega
  have h3 : (L.drop (p + 1)).take (j - p - 1) ++ L.drop j = L.drop (p + 1) := by
    refine Eq.trans ?_ (List.take_append_drop (j - p - 1) (L.drop (p + 1)))
    rw [List.drop_drop, hd_drop']
  have h4 : L.drop j = (L[j]'hj) :: L.drop (j + 1) :=
    List.drop_eq_getElem_cons hj
  have hL : L = (L.take p ++ (L[p]'hp :: ((L.drop (p + 1)).take (j - p - 1) ++ [L[j]'hj]))) ++
      L.drop (j + 1) := by
    calc L = L.take p ++ L.drop p := (List.take_append_drop p L).symm
    _ = L.take p ++ ((L[p]'hp) :: L.drop (p + 1)) := by rw [h2]
    _ = L.take p ++ ((L[p]'hp) :: ((L.drop (p + 1)).take (j - p - 1) ++ L.drop j)) := by rw [h3]
    _ = L.take p ++
        ((L[p]'hp) :: ((L.drop (p + 1)).take (j - p - 1) ++ ((L[j]'hj) :: L.drop (j + 1)))) := by
        rw [h4]
    _ = (L.take p ++ (L[p]'hp :: ((L.drop (p + 1)).take (j - p - 1) ++ [L[j]'hj]))) ++ L.drop
        (j + 1) := by
          rw [List.append_assoc, List.cons_append, List.append_assoc, List.singleton_append]
  -- apply the general absorber
  obtain ⟨s, hs_mem, hs_set, hs_r⟩ :=
    pruneWalk_survivor_before_empties_gen (L.take p) (L[p]'hp)
      ((L.drop (p + 1)).take (j - p - 1) ++ [L[j]'hj]) (L.drop (j + 1)) none []
          (⟨[], [], []⟩ : PruneWalkResult Q)
      h_star (L[j]'hj).r
      (by
        intro e he
        rcases List.mem_append.mp he with hm | hm
        · exact h_take_empty e hm
        · rcases List.mem_singleton.mp hm with rfl
          exact h_k_empty)
      (by
        have hmap : List.map (fun x => x.r) ((L.drop (p + 1)).take (j - p - 1) ++ [L[j]'hj])
            = List.map (fun x => x.r) ((L.drop (p + 1)).take (j - p - 1)) ++ (L[j]'hj).r :: [] := by
          rw [List.map_append, List.map_cons, List.map_nil]
        rw [hmap]
        exact List.mem_append.mpr (Or.inr (by simp)))
  refine ⟨s, ?_, hs_set, hs_r⟩
  rw [hL]
  exact hs_mem

/-- **Step ranks are distinct (general version):** the step output of ANY
    component has distinct ranks: left children get `poolSize + n` (distinct,
    `≥ poolSize`), right children get `c.rank n` (injective, `< poolSize`).
    Unlike `step_ranks_nodup`, this does not need `rank = id`. -/
lemma step_ranks_nodup_gen {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol) :
    ((step nba c x).map (·.r)).Nodup := by
  rw [step, List.map_flatMap, List.nodup_flatMap]
  constructor
  · -- Each position's rank-pair `[poolSize + n, c.rank n]` is nodup.
    intro n hn
    have hn_lt : n < c.arity := List.mem_range.mp hn
    rw [dite_eq_left hn_lt]
    change List.Nodup [poolSize + n, (c.rank ⟨n, hn_lt⟩ : ℕ)]
    have hne : poolSize + n ≠ (c.rank ⟨n, hn_lt⟩ : ℕ) := by
      have := (c.rank ⟨n, hn_lt⟩).isLt
      omega
    exact List.nodup_cons.mpr ⟨by simpa using hne, List.nodup_singleton _⟩
  · -- Distinct positions give disjoint rank-pairs.
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.getElem_range hi, List.getElem_range hj]
    have hi_lt : i < c.arity := by rw [List.length_range] at hi; exact hi
    have hj_lt : j < c.arity := by rw [List.length_range] at hj; exact hj
    simp only [Function.onFun, dite_eq_left hi_lt, dite_eq_left hj_lt]
    change List.Disjoint [poolSize + i, (c.rank ⟨i, hi_lt⟩ : ℕ)]
           [poolSize + j, (c.rank ⟨j, hj_lt⟩ : ℕ)]
    have hres_ne : (c.rank ⟨i, hi_lt⟩ : ℕ) ≠ (c.rank ⟨j, hj_lt⟩ : ℕ) := by
      intro hcon
      have hfin : c.rank ⟨i, hi_lt⟩ = c.rank ⟨j, hj_lt⟩ := Fin.eq_of_val_eq hcon
      have hind := c.rank_injective hfin
      exact (Nat.ne_of_lt hij) (congrArg Fin.val hind)
    intro v hv1 hv2
    simp only [List.mem_cons,  List.not_mem_nil, or_false] at hv1 hv2
    have hlt_i := (c.rank ⟨i, hi_lt⟩).isLt
    have hlt_j := (c.rank ⟨j, hj_lt⟩).isLt
    rcases hv1 with hv1 | hv1 <;> rcases hv2 with hv2 | hv2 <;> omega

lemma pruneWalk_ranks_nodup (ps : PreSlice Q)
    (held : Option (PreEntry Q)) (trailing : List ℕ) (acc : PruneWalkResult Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h : (acc.sliceRev.map (·.r) ++ (held.toList.map (·.r) ++ (trailing ++
          ps.map (·.r)))).Nodup) :
    ((pruneWalk ps held trailing acc).sliceRev.map (·.r)).Nodup := by
  -- Auxiliary: `minD` of a non-empty list is one of its elements.
  have hminD_mem : ∀ (x : ℕ) (xs : List ℕ), (x :: xs).minD x ∈ x :: xs := by
    intro x xs
    by_cases hm : (x :: xs).minD x = x
    · rw [hm]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (List.minD_cons_neq_mem xs rfl hm)
  induction ps generalizing held trailing acc with
  | nil =>
    cases held with
    | none =>
      -- pruneWalk [] none trailing acc = acc.
      simp only [Option.toList_none, List.map_nil, List.nil_append, List.append_nil ] at h
      -- h : (acc.sliceRev.map (·.r) ++ trailing).Nodup
      exact h.of_append_left
    | some e =>
      -- pruneWalk [] (some e) trailing acc emits ⟨e.s, minD⟩.
      simp only [Option.toList_some, List.map_cons, List.map_nil, 
                 List.append_nil, List.singleton_append] at h
      -- h : (acc.sliceRev.map (·.r) ++ e.r :: trailing).Nodup
      have hA : (acc.sliceRev.map (·.r)).Nodup := h.of_append_left
      have hdisj := List.disjoint_of_nodup_append h
      have hmem := hminD_mem e.r trailing
      -- Goal is defeq to ((e.r :: trailing).minD e.r :: acc.sliceRev.map (·.r)).Nodup.
      exact List.nodup_cons.mpr ⟨fun hin => hdisj hin hmem, hA⟩
  | cons e rest ih =>
    by_cases hne : e.s.Nonempty
    · cases held with
      | none =>
        simp only [pruneWalk, ↓ite_eq_left hne]
        apply ih
        simp only [Option.toList_none, List.map_nil, List.nil_append, List.map_cons ] at h
        -- h : (acc.sliceRev.map (·.r) ++ trailing ++ e.r :: rest.map).Nodup
        change (acc.sliceRev.map (·.r) ++ e.r :: rest.map (·.r)).Nodup
        exact h.sublist (List.Sublist.append_left
          (List.sublist_append_of_sublist_right (List.Sublist.refl _)) _)
      | some hd =>
        simp only [pruneWalk, ↓ite_eq_left hne]
        apply ih
        simp only [Option.toList_some, List.map_cons, List.map_nil, 
                    List.singleton_append, List.map_cons ] at h
        -- h : (acc.sliceRev.map (·.r) ++ hd.r :: trailing ++ e.r :: rest.map).Nodup
        change ((⟨hd.s, (hd.r :: trailing).minD hd.r⟩ :: acc.sliceRev).map (·.r) ++
              e.r :: rest.map (·.r)).Nodup
        rw [List.map_cons, List.cons_append]
        -- goal : ((hd.r :: trailing).minD hd.r ::
        --         (acc.sliceRev.map (·.r) ++ e.r :: rest.map)).Nodup
        rw [List.nodup_append] at h
        obtain ⟨hA, hBC, hdisj⟩ := h
        rw [List.nodup_cons] at hBC
        obtain ⟨hhd_notin, hBC'⟩ := hBC
        rw [List.nodup_append] at hBC'
        obtain ⟨hT, hX, hdisjTX⟩ := hBC'
        have hmem := hminD_mem hd.r trailing
        -- The tail (acc.sliceRev.map ++ e.r :: rest.map) is nodup (sublist of h's tail).
        have htail : (acc.sliceRev.map (·.r) ++ e.r :: rest.map (·.r)).Nodup := by
          rw [List.nodup_append]
          refine ⟨hA, hX, fun a ha b hb =>
            hdisj a ha b (List.mem_cons_of_mem _ (List.mem_append_right _ hb))⟩
        refine List.nodup_cons.mpr ⟨?_, htail⟩
        intro hin
        rcases List.mem_append.mp hin with hinA | hinX
        · -- m ∈ acc.sliceRev.map, but m ∈ hd.r :: trailing ⊆ hd.r :: (trailing ++ ...)
          have hm_in : (hd.r :: trailing).minD hd.r ∈
              hd.r :: (trailing ++ e.r :: rest.map (·.r)) := by
            rcases List.mem_cons.mp hmem with heq | hmT
            · rw [heq]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ hmT)
          exact (hdisj _ hinA _ hm_in) rfl
        · -- m ∈ e.r :: rest.map; but m ∈ hd.r :: trailing, disjoint from rest
          rcases List.mem_cons.mp hmem with heq | hmT
          · rw [heq] at hinX; exact hhd_notin (List.mem_append_right _ hinX)
          · exact (hdisjTX _ hmT _ hinX) rfl
    · -- Empty entry: accumulate into trailing.
      simp only [pruneWalk, ↓ite_eq_right hne]
      apply ih
      simp only [List.map_cons] at h
      -- h : (acc.sliceRev.map (·.r) ++ (held.toList.map (·.r) ++
      --      (trailing ++ e.r :: rest.map))).Nodup  (right-nested)
      -- goal : (acc.sliceRev.map (·.r) ++ (held.toList.map (·.r) ++
      --         ((e.r :: trailing) ++ rest.map))).Nodup  — a permutation.
      refine (List.Perm.nodup_iff ?_).mpr h
      repeat' apply List.Perm.append_left
      exact List.perm_middle.symm


/-- **Generic rank-injectivity from `Nodup` (the shared `h_inj` form):** a
    slice whose rank-map is `Nodup` carries pairwise-distinct ranks at
    distinct slots — the hypothesis form the normalize machinery consumes.
    (Previously re-derived inline at five call sites.) -/
lemma ranks_injective_of_map_nodup {ps : PreSlice Q}
    (h : (ps.map (·.r)).Nodup) :
    ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r := by
  intro a b ha hb hab hcon
  have hpw : (ps.map (·.r)).Pairwise (· ≠ ·) := h
  have hmap_len : (ps.map (·.r)).length = ps.length := by simp
  have hget_a : (ps.map (·.r))[a]'(by rw [hmap_len]; exact ha) = (ps[a]'ha).r := by
    simp only [List.getElem_map]
  have hget_b : (ps.map (·.r))[b]'(by rw [hmap_len]; exact hb) = (ps[b]'hb).r := by
    simp only [List.getElem_map]
  by_contra hne
  have hlt : a < b ∨ b < a := by omega
  rcases hlt with hlt | hgt
  · have := List.pairwise_iff_getElem.mp hpw a b (by rw [hmap_len]; exact ha)
      (by rw [hmap_len]; exact hb) hlt
    rw [hget_a, hget_b] at this
    exact absurd hcon this
  · have := List.pairwise_iff_getElem.mp hpw b a (by rw [hmap_len]; exact hb)
      (by rw [hmap_len]; exact ha) hgt
    rw [hget_b, hget_a] at this
    exact absurd hcon.symm this

/-- **`prune` produces distinct ranks:** If the input pre-slice has distinct
    ranks, then the pruned slice has distinct ranks. This is the key invariant
    making the surviving slice a valid ranked slice, and it feeds
    `sorted_nodup_pos_le_rank` for cross-component monotonicity. -/
lemma prune_ranks_nodup (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h : (ps.map (·.r)).Nodup) :
    ((prune ps).slice.map (·.r)).Nodup := by
  change (((pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse).map (·.r)).Nodup
  rw [List.map_reverse, List.nodup_reverse]
  apply pruneWalk_ranks_nodup
  simpa using h


/-- **Pointwise rank distinctness** (the `h_dist` form of `prune_ranks_nodup`):
    two distinct slots of the pruned slice carry distinct ranks. -/
lemma prune_slice_rank_ne {poolSize : ℕ} (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
    (hb : b < (prune (step nba c x)).slice.length) (hab : a ≠ b) :
    ((prune (step nba c x)).slice[a]'ha).r ≠ ((prune (step nba c x)).slice[b]'hb).r :=
  ranks_injective_of_map_nodup
    (prune_ranks_nodup _ (step_ranks_nodup_gen nba c x)) a b ha hb hab


lemma reducedSucc_eq_leftChild_union_rightChild {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (i : Fin c.arity) (x : Symbol) :
    reducedSucc nba c i x = leftChild nba c i x ∪ rightChild nba c i x := by
  rw [leftChild, rightChild]
  exact (Set.inter_union_sdiff _ _).symm


/-- **B2:** If an accepting state `q'` is in the image of `Qt` under `x`,
    then it lies in some left child (`reducedSucc ∩ accept`).

    *Proof:* `reducedSucc_union_eq_image` gives `∃ k, q' ∈ reducedSucc(c, k, x)`.
    Since `q' ∈ accept`, `q' ∈ reducedSucc(c, k, x) ∩ accept = leftChild`. -/
lemma accepting_successor_in_some_leftChild {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (q' : Q) (hq' : q' ∈ nba.accept)
    (himg : q' ∈ nba.setImage c.Qt x) :
    ∃ k : Fin c.arity, q' ∈ leftChild nba c k x := by
  rw [← reducedSucc_union_eq_image nba c x] at himg
  simp only [Set.mem_iUnion] at himg
  obtain ⟨k, hk⟩ := himg
  exact ⟨k, ⟨hk, hq'⟩⟩
/-- **B2:** If an accepting state `q'` is in the image of `Qt` under `x`,
    then it lies in some left child (`reducedSucc ∩ accept`).

    *Proof:* `reducedSucc_union_eq_image` gives `∃ k, q' ∈ reducedSucc(c, k, x)`.
    Since `q' ∈ accept`, `q' ∈ reducedSucc(c, k, x) ∩ accept = leftChild`. -/
lemma green_iff_in_slice_and_ranksAtEmpty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) :
    r ∈ (prune ps).green ↔
      r ∈ (prune ps).slice.map (·.r) ∧
      r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty := by
  simp only [prune_green, Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq]

/-- **M4.2 frozen-count bridge (C1 singletons survive the merge):** if the
    pruned slice has `≥ k` entries with rank `< k`, so does the merged slice
    (for any admissible spec with `k ≤ K`).  Mechanism: each `< k` pruned
    entry IS its group's merged entry (`mergeSlice_get_of_lt_k`), so its rank
    occurs in the merged `< k` filter; the merged ranks are pairwise distinct
    (`mergeSlice_ranks_nodup`), so the occurrence set only grows and the
    `toFinset`-card counting transfers the bound. -/
lemma merged_frozen_of_pruned {ps : PreSlice Q}
    (k K : ℕ) (σ : MergeSpec ps K) (hkK : k ≤ K)
    (hr_nodup : (ps.map (·.r)).Nodup)
    (hf : k ≤ (ps.filter (fun e => e.r < k)).length) :
    k ≤ ((mergeSlice ps σ).filter (fun e => e.r < k)).length := by
  classical
  -- every pruned <k entry's rank occurs in the merged <k filter
  have hsub : ∀ v ∈ (ps.filter (fun e => e.r < k)).map (·.r),
      v ∈ ((mergeSlice ps σ).filter (fun e => e.r < k)).map (·.r) := by
    intro v hv
    obtain ⟨e, he_mem, he_r⟩ := List.mem_map.mp hv
    have he_lt : e.r < k := decide_eq_true_iff.mp (List.mem_filter.mp he_mem).2
    obtain ⟨l, hl_len, hl_get⟩ := List.mem_iff_getElem.mp
      (List.mem_filter.mp he_mem).1
    have hlt : (ps[l]'hl_len).r < k := by
      rw [hl_get]; exact he_lt
    have hget : (mergeSlice ps σ)[mergeSlotOf σ ⟨l, hl_len⟩] = ps[l]'hl_len :=
      mergeSlice_get_of_lt_k σ hkK ⟨l, hl_len⟩ hlt
    have hbnd : (mergeSlotOf σ ⟨l, hl_len⟩ : ℕ) < (mergeSlice ps σ).length :=
      (mergeSlotOf σ ⟨l, hl_len⟩).isLt
    have hent : ((mergeSlice ps σ)[mergeSlotOf σ ⟨l, hl_len⟩]
        : PreEntry Q) ∈ (mergeSlice ps σ).filter (fun e => e.r < k) := by
      refine List.mem_filter.mpr ⟨List.getElem_mem hbnd, ?_⟩
      rw [hget, hl_get]
      exact decide_eq_true_iff.mpr he_lt
    exact List.mem_map.mpr
      ⟨(mergeSlice ps σ)[mergeSlotOf σ ⟨l, hl_len⟩], hent, by
        rw [hget, hl_get]; exact he_r⟩
  -- both rank lists are Nodup
  have hA_nodup : ((ps.filter (fun e => e.r < k)).map (·.r)).Nodup :=
    hr_nodup.sublist (List.Sublist.map (fun x : PreEntry Q => x.r)
      List.filter_sublist)
  have hB_nodup : (((mergeSlice ps σ).filter (fun e => e.r < k)).map (·.r)).Nodup :=
    (mergeSlice_ranks_nodup σ (ranks_injective_of_map_nodup hr_nodup)).sublist
      (List.Sublist.map (fun x : PreEntry Q => x.r) List.filter_sublist)
  -- the counting
  have hcard : ((ps.filter (fun e => e.r < k)).map (·.r)).toFinset.card
      ≤ (((mergeSlice ps σ).filter (fun e => e.r < k)).map (·.r)).toFinset.card := by
    apply Finset.card_le_card
    intro v hv
    rw [List.mem_toFinset]
    exact hsub v (List.mem_toFinset.mp hv)
  rw [List.toFinset_card_of_nodup hA_nodup, List.toFinset_card_of_nodup hB_nodup,
    List.length_map, List.length_map] at hcard
  exact hf.trans hcard

/-- **Dominating rank is at most any green rank:** If `r` is green
    (i.e. `r ∈ G`), then `domRank = minD (2|Q|+1) (G ++ R) ≤ r`, since `r ∈ G → r ∈ G ++ R`
    and the minimum is at most every element. -/
lemma step_pairwise_disjoint (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (x : Symbol) :
    (step nba c x).Pairwise (fun e₁ e₂ => Disjoint e₁.s e₂.s) := by
  have h_intra : ∀ (k : Fin c.arity),
      [(⟨leftChild nba c k x, poolSize + (k : ℕ)⟩ : PreEntry Q),
       (⟨rightChild nba c k x, (c.rank k : ℕ)⟩ : PreEntry Q)].Pairwise
        (fun a b => Disjoint a.s b.s) := by
    intro k
    apply List.Pairwise.cons
    · intro b hb
      rw [List.mem_cons] at hb
      rcases hb with rfl | hb
      · rw [leftChild, rightChild]
        exact Set.disjoint_left.mpr (fun x hxA hxB => hxB.2 hxA.2)
      · simp at hb
    · apply List.Pairwise.cons
      · intro b hb; simp at hb
      · exact List.Pairwise.nil
  have h_inter : ∀ (k l : Fin c.arity), k ≠ l →
      ∀ a ∈ [(⟨leftChild nba c k x, poolSize + (k : ℕ)⟩ : PreEntry Q),
             (⟨rightChild nba c k x, (c.rank k : ℕ)⟩ : PreEntry Q)],
      ∀ b ∈ [(⟨leftChild nba c l x, poolSize + (l : ℕ)⟩ : PreEntry Q),
             (⟨rightChild nba c l x, (c.rank l : ℕ)⟩ : PreEntry Q)],
      Disjoint a.s b.s := by
    intro k l hkl a ha b hb
    have hdisj : Disjoint (reducedSucc nba c k x) (reducedSucc nba c l x) :=
      reducedSucc_disjoint nba c k l x hkl
    rw [List.mem_cons] at ha hb
    cases ha with
    | inl ha => cases hb with
      | inl hb =>
        rw [ha, hb]
        exact hdisj.mono (fun _ hx => hx.1) (fun _ hx => hx.1)
      | inr hb =>
        rw [ha]
        rw [List.mem_cons] at hb
        cases hb with
        | inl hb => rw [hb]; exact hdisj.mono (fun _ hx => hx.1) (fun _ hx => hx.1)
        | inr hb => simp at hb
    | inr ha =>
      rw [List.mem_cons] at ha
      cases ha with
      | inl ha => cases hb with
        | inl hb =>
          rw [ha, hb]
          exact hdisj.mono (fun _ hx => hx.1) (fun _ hx => hx.1)
        | inr hb =>
          rw [ha]
          rw [List.mem_cons] at hb
          cases hb with
          | inl hb => rw [hb]; exact hdisj.mono (fun _ hx => hx.1) (fun _ hx => hx.1)
          | inr hb => simp at hb
      | inr ha => simp at ha
  have pw_append : ∀ (l₁ l₂ : PreSlice Q),
      l₁.Pairwise (fun a b => Disjoint a.s b.s) →
      l₂.Pairwise (fun a b => Disjoint a.s b.s) →
      (∀ a ∈ l₁, ∀ b ∈ l₂, Disjoint a.s b.s) →
      (l₁ ++ l₂).Pairwise (fun a b => Disjoint a.s b.s) := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ _ h₂ _; exact h₂
    | cons hd tl ih =>
      intro l₂ h₁ h₂ hcross
      cases h₁ with
      | cons hhd htl =>
        apply List.Pairwise.cons
        · intro b hb
          rcases List.mem_append.mp hb with htl | hl₂
          · exact hhd b htl
          · exact hcross hd (by simp) b hl₂
        · exact ih l₂ htl h₂ (fun a ha b hb => hcross a (List.mem_cons_of_mem _ ha) b hb)
  have hrange : ∀ (n : ℕ),
      ((List.range n).flatMap (fun m =>
        if hm : m < c.arity then
          let k : Fin c.arity := ⟨m, hm⟩
          [(⟨leftChild nba c k x, poolSize + m⟩ : PreEntry Q),
           (⟨rightChild nba c k x, (c.rank k : ℕ)⟩ : PreEntry Q)]
        else [])).Pairwise (fun a b => Disjoint a.s b.s) := by
    intro n
    induction n with
    | zero => simp [List.range_zero, List.flatMap_nil]
    | succ n ih =>
      simp only [List.range_succ, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      by_cases hn : n < c.arity
      · rw [show (if h : n < c.arity then
            [(⟨leftChild nba c ⟨n,h⟩ x, poolSize + n⟩ : PreEntry Q),
             (⟨rightChild nba c ⟨n,h⟩ x, (c.rank ⟨n,h⟩ : ℕ)⟩ : PreEntry Q)]
          else []) =
          [(⟨leftChild nba c ⟨n,hn⟩ x, poolSize + n⟩ : PreEntry Q),
           (⟨rightChild nba c ⟨n,hn⟩ x, (c.rank ⟨n,hn⟩ : ℕ)⟩ : PreEntry Q)]
          from dite_eq_left hn]
        have hfn : ([(⟨leftChild nba c ⟨n,hn⟩ x, poolSize + n⟩ : PreEntry Q),
                    (⟨rightChild nba c ⟨n,hn⟩ x, (c.rank ⟨n,hn⟩ : ℕ)⟩ : PreEntry Q)]).Pairwise
            (fun a b => Disjoint a.s b.s) := h_intra ⟨n, hn⟩
        have hrest : ((List.range n).flatMap (fun m =>
          if hm : m < c.arity then
            let k : Fin c.arity := ⟨m, hm⟩
            [(⟨leftChild nba c k x, poolSize + m⟩ : PreEntry Q),
             (⟨rightChild nba c k x, (c.rank k : ℕ)⟩ : PreEntry Q)]
          else [])).Pairwise (fun a b => Disjoint a.s b.s) := ih
        have hcross : ∀ a ∈ (List.range n).flatMap (fun m =>
            if hm : m < c.arity then
              let k : Fin c.arity := ⟨m, hm⟩
              [(⟨leftChild nba c k x, poolSize + m⟩ : PreEntry Q),
               (⟨rightChild nba c k x, (c.rank k : ℕ)⟩ : PreEntry Q)]
            else []),
          ∀ b ∈ [(⟨leftChild nba c ⟨n,hn⟩ x, poolSize + n⟩ : PreEntry Q),
                 (⟨rightChild nba c ⟨n,hn⟩ x, (c.rank ⟨n,hn⟩ : ℕ)⟩ : PreEntry Q)],
          Disjoint a.s b.s := by
          intro a ha b hb
          rw [List.mem_flatMap] at ha
          obtain ⟨m, hm_range, ha⟩ := ha
          have hm_lt_n : m < n := by simpa using hm_range
          have hm_arity : m < c.arity := by omega
          rw [dite_eq_left hm_arity] at ha
          have hnm : (⟨n, hn⟩ : Fin c.arity) ≠ (⟨m, hm_arity⟩ : Fin c.arity) := by
            intro heq; simp at heq; omega
          exact Disjoint.symm (h_inter ⟨n, hn⟩ ⟨m, hm_arity⟩ hnm b hb a ha)
        exact pw_append _ _ hrest hfn hcross
      · rw [dite_eq_right hn, List.append_nil]; exact ih
  exact hrange c.arity

/-- **Step entries with equal nonempty sets have equal ranks:** the step tuple
    is pairwise disjoint, so two entries sharing a nonempty set coincide.
    (Extracted from `prune_survivor_rank_ge`; used by the k-never-red
    consolidated-rank argument.) -/
lemma step_rank_eq_of_set_eq (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (x : Symbol)
    (e₀ e' : PreEntry Q) (he₀ : e₀ ∈ step nba c x) (he' : e' ∈ step nba c x)
    (hs : e'.s = e₀.s) (hne₀ : e₀.s.Nonempty) :
    e'.r = e₀.r := by
  have hpw := step_pairwise_disjoint nba c x
  obtain ⟨i', hi', hget'⟩ := List.mem_iff_getElem.mp he'
  obtain ⟨i₀, hi₀, hget₀⟩ := List.mem_iff_getElem.mp he₀
  have hget'' : List.get (step nba c x) ⟨i', hi'⟩ = e' := by
    rw [List.get_eq_getElem]; exact hget'
  have hget₀' : List.get (step nba c x) ⟨i₀, hi₀⟩ = e₀ := by
    rw [List.get_eq_getElem]; exact hget₀
  have h_idx_eq : i' = i₀ := by
    by_contra hne_idx
    rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
    · have h_pair := List.pairwise_iff_get.mp hpw ⟨i', hi'⟩ ⟨i₀, hi₀⟩ hlt
      rw [hget'', hget₀'] at h_pair
      rw [hs] at h_pair
      have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
      rw [Set.inter_self] at h_inter
      exact absurd h_inter hne₀.ne_empty
    · have h_pair := List.pairwise_iff_get.mp hpw ⟨i₀, hi₀⟩ ⟨i', hi'⟩ hgt
      rw [hget₀', hget''] at h_pair
      rw [hs] at h_pair
      have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
      rw [Set.inter_self] at h_inter
      exact absurd h_inter hne₀.ne_empty
  subst h_idx_eq
  exact congrArg PreEntry.r (hget''.symm.trans hget₀')


lemma step_covers_reducedSucc {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol) :
    (⋃ k : Fin c.arity, reducedSucc nba c k x) ⊆
    (⋃ e ∈ step nba c x, (e : PreEntry Q).s) := by
  intro q' hq'
  simp only [Set.mem_iUnion] at hq' ⊢
  obtain ⟨k, hk⟩ := hq'
  rw [reducedSucc_eq_leftChild_union_rightChild] at hk
  rw [Set.mem_union] at hk
  have hk_val : (k : ℕ) < c.arity := k.2
  have hk_mem : (k : ℕ) ∈ List.range c.arity := List.mem_range.mpr hk_val
  rcases hk with h_left | h_right
  · refine ⟨⟨leftChild nba c k x, poolSize + (k : ℕ)⟩, ?_, h_left⟩
    simp only [step, List.mem_flatMap]
    refine ⟨k, hk_mem, ?_⟩
    simp
  · refine ⟨⟨rightChild nba c k x, c.rank k⟩, ?_, h_right⟩
    simp only [step, List.mem_flatMap]
    refine ⟨k, hk_mem, ?_⟩
    simp

/-- Length of a flatMap over a range with constant block length 2. -/
lemma flatMap_range_two_length {β : Type*} (f : ℕ → List β) (N : ℕ)
    (hlen : ∀ n, n < N → (f n).length = 2) :
    ((List.range N).flatMap f).length = 2 * N := by
  rw [List.length_flatMap]
  rw [List.map_congr_left fun n hn => hlen n (List.mem_range.mp hn)]
  rw [show (List.range N).map (fun _ => 2) = (List.range N).map (Function.const _ 2) from rfl,
      List.map_const, List.length_range]
  simp only [List.sum_replicate]
  change N * 2 = 2 * N
  omega

/-- Indexing into a flatMap of constant-2 blocks: index `2*m+1` lands on the
    second element of block `m` (getElem? form, avoids dependent proofs). -/
lemma flatMap_range_two_getElem?_snd {β : Type*} (f : ℕ → List β) (N m : ℕ)
    (hlen : ∀ n, n < N → (f n).length = 2) (hm : m < N) :
    ((List.range N).flatMap f)[2*m+1]? = (f m)[1]? := by
  have hlm : ((List.range m).flatMap f).length = 2 * m :=
    flatMap_range_two_length f m (fun n hn => hlen n (by omega))
  have h1 : List.range N = (List.range (m + 1)) ++ (List.range (N-(m + 1))).map (m+1 + ·) := by
    have h := @List.range_add (m + 1) (N-(m + 1))
    rw [show m+1+(N-(m + 1)) = N from by omega] at h
    exact h
  have h2 : List.range (m + 1) = List.range m ++ [m] := List.range_succ
  rw [h1, h2, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  calc (((List.range m).flatMap f ++ f m) ++ ((List.range (N-(m + 1))).map (m+1 + ·)).flatMap
      f)[2*m+1]?
      = ((List.range m).flatMap f ++ f m)[2*m+1]? :=
        List.getElem?_append_left (by rw [List.length_append, hlm, hlen m hm]; omega)
    _ = (f m)[2*m+1 - ((List.range m).flatMap f).length]? :=
        List.getElem?_append_right (by rw [hlm]; omega)
    _ = (f m)[1]? := by rw [hlm, show 2*m+1-2*m = 1 from by omega]

/-- Indexing into a flatMap of constant-2 blocks: index `2*m` lands on the
    first element of block `m` (getElem? form). -/
lemma flatMap_range_two_getElem?_fst {β : Type*} (f : ℕ → List β) (N m : ℕ)
    (hlen : ∀ n, n < N → (f n).length = 2) (hm : m < N) :
    ((List.range N).flatMap f)[2*m]? = (f m)[0]? := by
  have hlm : ((List.range m).flatMap f).length = 2 * m :=
    flatMap_range_two_length f m (fun n hn => hlen n (by omega))
  have h1 : List.range N = (List.range (m + 1)) ++ (List.range (N-(m + 1))).map (m+1 + ·) := by
    have h := @List.range_add (m + 1) (N-(m + 1))
    rw [show m+1+(N-(m + 1)) = N from by omega] at h
    exact h
  have h2 : List.range (m + 1) = List.range m ++ [m] := List.range_succ
  rw [h1, h2, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  calc (((List.range m).flatMap f ++ f m) ++ ((List.range (N-(m + 1))).map (m+1 + ·)).flatMap
      f)[2*m]?
      = ((List.range m).flatMap f ++ f m)[2*m]? :=
        List.getElem?_append_left (by rw [List.length_append, hlm, hlen m hm]; omega)
    _ = (f m)[2*m - ((List.range m).flatMap f).length]? :=
        List.getElem?_append_right (by rw [hlm])
    _ = (f m)[0]? := by rw [hlm, show 2*m-2*m = 0 from by omega]

/-- **B3:** The left child of position `k` in `step nba c x` has rank
    `poolSize + k.val`, which is strictly greater than all ranks in `c`
    (since `c.rank : Fin arity → Fin poolSize`, all ranks are `< poolSize`).

    Stated as a membership fact: the entry
    `⟨leftChild nba c k x, poolSize + k.val⟩` appears in `step nba c x`. -/
lemma leftChild_rank_is_fresh {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (k : Fin c.arity) (x : Symbol) :
    ⟨leftChild nba c k x, poolSize + (k : ℕ)⟩ ∈ step nba c x := by
  have hk_val : (k : ℕ) < c.arity := k.2
  have hk_mem : (k : ℕ) ∈ List.range c.arity := List.mem_range.mpr hk_val
  simp only [step, List.mem_flatMap]
  refine ⟨k, hk_mem, ?_⟩
  simp

/-- **Right-child rank is the original rank (hmono Gap 3 building block):**
    The right child of position `k` appears in the step output with rank
    `(c.rank k : ℕ)` — the SAME rank as position `k` in the original component.
    (No `hnorm` hypothesis needed — this is by `step`'s definition.)

    This is the key fact for the step monotonicity "right-child" case: the
    right child inherits the original rank, so its rank-tree path matches
    `c`'s path to position `k` (since left children have higher ranks
    `≥ poolSize > c.rank k` and don't affect the parent relations among
    right children). -/
lemma rightChild_rank_is_original {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (k : Fin c.arity) (x : Symbol) :
    ⟨rightChild nba c k x, (c.rank k : ℕ)⟩ ∈ step nba c x := by
  have hk_val : (k : ℕ) < c.arity := k.2
  have hk_mem : (k : ℕ) ∈ List.range c.arity := List.mem_range.mpr hk_val
  simp only [step, List.mem_flatMap]
  refine ⟨k, hk_mem, ?_⟩
  simp

/-- `step nba c x` has length `2 * c.arity` (each position produces a left-child
    and a right-child entry). -/
lemma step_length {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol) :
    (step nba c x).length = 2 * c.arity := by
  unfold step
  rw [List.length_flatMap]
  have heq : ∀ (n : ℕ), n < c.arity →
      ((if hn : n < c.arity then
        let j : Fin c.arity := ⟨n, hn⟩
        [⟨leftChild nba c j x, poolSize + n⟩,
         ⟨rightChild nba c j x, (c.rank j : ℕ)⟩] else ([] : PreSlice Q)).length) = 2 := by
    intro n hn
    rw [dite_eq_left hn]
    simp only [List.length_cons, List.length_nil]
  rw [List.map_congr_left fun n hn => heq n (List.mem_range.mp hn)]
  rw [show (List.range c.arity).map (fun _ => 2) =
        (List.range c.arity).map (Function.const _ 2) from rfl,
      List.map_const, List.length_range]
  simp only [List.sum_replicate]
  -- Goal: c.arity • 2 = 2 * c.arity, where • is Nat multiplication (via smul).
  change c.arity * 2 = 2 * c.arity
  omega

/-- **Step rank < poolSize ⟹ right child (hmono Gap 3 building block):**
    Any entry in `step nba c x` whose rank is `< poolSize` must be a right child
    (with rank `(c.rank p : ℕ)` for some position `p`). Left children have ranks
    `poolSize + p ≥ poolSize`, so they cannot have rank `< poolSize`.

    This is the key structural fact for step monotonicity: for `k ≤ poolSize`,
    the k-cut of a profile in the step output only involves right children's
    ranks (= `c`'s original ranks), since left children's ranks `≥ poolSize ≥ k`
    are at or beyond the k-cut boundary. -/
lemma step_rank_lt_poolSize_is_rightChild {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (e : PreEntry Q) (he : e ∈ step nba c x) (hr : e.r < poolSize) :
    ∃ p : Fin c.arity, e.s = rightChild nba c p x ∧ e.r = (c.rank p : ℕ) := by
  simp only [step, List.mem_flatMap] at he
  obtain ⟨n, hn_mem, hn_in⟩ := he
  have hn_val : n < c.arity := List.mem_range.mp hn_mem
  rw [dite_eq_left hn_val] at hn_in
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn_in
  rcases hn_in with heq1 | heq2
  · exfalso
    have : e.r = poolSize + n := by rw [heq1]
    omega
  · refine ⟨⟨n, hn_val⟩, ?_, ?_⟩
    · rw [heq2]
    · rw [heq2]

-- Bookkeeping fact **B3** (PLAN.md): the shape disjunction for step entries.
-- Unlike `step_rank_lt_poolSize_is_rightChild` this makes NO assumption on
-- the rank, so it applies in the small-arity regime where a fresh left-child
-- rank can sit below the dominating rank.
/-- **Step-entry shape (B3):** every entry of `step nba c x` is either a
    left-child entry (fresh rank `poolSize + p ≥ poolSize`) or a right-child
    entry (original rank `(c.rank p : ℕ) < poolSize`). -/
lemma step_entry_shape {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (e : PreEntry Q) (he : e ∈ step nba c x) :
    (∃ p : Fin c.arity, e = ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩)
    ∨ (∃ p : Fin c.arity, e = ⟨rightChild nba c p x, (c.rank p : ℕ)⟩) := by
  simp only [step, List.mem_flatMap] at he
  obtain ⟨n, hn_mem, hn_in⟩ := he
  have hn_val : n < c.arity := List.mem_range.mp hn_mem
  rw [dite_eq_left hn_val] at hn_in
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn_in
  rcases hn_in with heq1 | heq2
  · exact Or.inl ⟨⟨n, hn_val⟩, heq1⟩
  · exact Or.inr ⟨⟨n, hn_val⟩, heq2⟩

/-- The `2*m+1`-th entry of `step nba c x` is position `m`'s right-child entry
    `⟨rightChild nba c m x, (c.rank m : ℕ)⟩` (getElem? form; position-level
    companion of `rightChild_rank_is_original`). -/
lemma step_getElem?_rightChild {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (m : Fin c.arity) :
    (step nba c x)[2 * (m : ℕ) + 1]? = some ⟨rightChild nba c m x, (c.rank m : ℕ)⟩ := by
  have hlen2 : ∀ n, n < c.arity →
      (if hn : n < c.arity then
        let i : Fin c.arity := ⟨n, hn⟩
        ([⟨leftChild nba c i x, poolSize + n⟩, ⟨rightChild nba c i x, (c.rank i : ℕ)⟩] : PreSlice Q)
        else ([] : PreSlice Q)).length = 2 := by
    intro n hn; rw [dite_eq_left hn]; rfl
  have hun : step nba c x = (List.range c.arity).flatMap (fun n =>
      if hn : n < c.arity then
        let i : Fin c.arity := ⟨n, hn⟩
        ([⟨leftChild nba c i x, poolSize + n⟩, ⟨rightChild nba c i x, (c.rank i : ℕ)⟩] : PreSlice Q)
        else ([] : PreSlice Q)) := rfl
  rw [hun, flatMap_range_two_getElem?_snd _ c.arity m hlen2 m.2]
  change ((if hm2 : (m : ℕ) < c.arity then
      let i : Fin c.arity := ⟨(m : ℕ), hm2⟩
      ([⟨leftChild nba c i x, poolSize + (m : ℕ)⟩, ⟨rightChild nba c i x, (c.rank i : ℕ)⟩] :
          PreSlice Q)
      else ([] : PreSlice Q)))[1]? = some ⟨rightChild nba c m x, (c.rank m : ℕ)⟩
  rw [dite_eq_left m.2]; rfl

lemma step_getElem?_leftChild {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (m : Fin c.arity) :
    (step nba c x)[2 * (m : ℕ)]? = some ⟨leftChild nba c m x, poolSize + (m : ℕ)⟩ := by
  have hlen2 : ∀ n, n < c.arity →
      (if hn : n < c.arity then
        let i : Fin c.arity := ⟨n, hn⟩
        ([⟨leftChild nba c i x, poolSize + n⟩, ⟨rightChild nba c i x, (c.rank i : ℕ)⟩] : PreSlice Q)
        else ([] : PreSlice Q)).length = 2 := by
    intro n hn; rw [dite_eq_left hn]; rfl
  have hun : step nba c x = (List.range c.arity).flatMap (fun n =>
      if hn : n < c.arity then
        let i : Fin c.arity := ⟨n, hn⟩
        ([⟨leftChild nba c i x, poolSize + n⟩, ⟨rightChild nba c i x, (c.rank i : ℕ)⟩] : PreSlice Q)
        else ([] : PreSlice Q)) := rfl
  rw [hun, flatMap_range_two_getElem?_fst _ c.arity m hlen2 m.2]
  change ((if hm2 : (m : ℕ) < c.arity then
      let i : Fin c.arity := ⟨(m : ℕ), hm2⟩
      ([⟨leftChild nba c i x, poolSize + (m : ℕ)⟩, ⟨rightChild nba c i x, (c.rank i : ℕ)⟩] :
          PreSlice Q)
      else ([] : PreSlice Q)))[0]? = some ⟨leftChild nba c m x, poolSize + (m : ℕ)⟩
  rw [dite_eq_left m.2]; rfl

/-- **The `2m`-th step entry IS position `m`'s left-child entry (M4.4c, was 7
    inline unpack dances in `step_profile_mono`).** -/
lemma step_entry_leftChild {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol) (j : Fin c.arity)
    (hj : 2 * (j : ℕ) < (step nba c x).length) :
    ((step nba c x)[2 * (j : ℕ)]'hj) = ⟨leftChild nba c j x, poolSize + (j : ℕ)⟩ := by
  classical
  obtain ⟨_hbound, hget⟩ := List.getElem?_eq_some_iff.mp
    (step_getElem?_leftChild nba c x j)
  exact hget

/-- **The `2m+1`-th step entry IS position `m`'s right-child entry (M4.4c, was
    7 inline unpack dances in `step_profile_mono`).** -/
lemma step_entry_rightChild {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol) (j : Fin c.arity)
    (hj : 2 * (j : ℕ) + 1 < (step nba c x).length) :
    ((step nba c x)[2 * (j : ℕ) + 1]'hj) = ⟨rightChild nba c j x, (c.rank j : ℕ)⟩ := by
  classical
  obtain ⟨_hbound, hget⟩ := List.getElem?_eq_some_iff.mp
    (step_getElem?_rightChild nba c x j)
  exact hget

/-- **The rank of the step entry at an even index `j = 2m` is `poolSize + m`
    (the LC(m) entry's rank; M4.4c, was two inline window-bound dances in
    `step_profile_mono`).** -/
lemma step_getElem_rank_leftChild {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (j : ℕ) (hj : j < (step nba c x).length) (hmod : j % 2 = 0)
    (hm : j / 2 < c.arity) :
    ((step nba c x)[j]'hj).r = poolSize + j / 2 := by
  classical
  have hj2 : j = 2 * (j / 2) := by omega
  have h1 : (step nba c x)[j]? =
      some ⟨leftChild nba c (⟨j / 2, hm⟩ : Fin c.arity) x, poolSize + j / 2⟩ := by
    conv_lhs => rw [hj2]
    exact step_getElem?_leftChild nba c x ⟨j / 2, hm⟩
  obtain ⟨h', hget'⟩ := List.getElem?_eq_some_iff.mp h1
  have hEq : ((step nba c x)[j]'hj : PreEntry Q) =
      ((step nba c x)[j]'h' : PreEntry Q) := rfl
  rw [hEq, hget']

/-- **The rank of the step entry at an odd index `j = 2m+1` is `c.rank m`
    (the RC(m) entry's rank; M4.4c, was two inline window-bound dances in
    `step_profile_mono`).** -/
lemma step_getElem_rank_rightChild {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (j : ℕ) (hj : j < (step nba c x).length) (hmod : j % 2 = 1)
    (hm : j / 2 < c.arity) :
    ((step nba c x)[j]'hj).r = (c.rank ⟨j / 2, hm⟩ : ℕ) := by
  classical
  have hj2 : j = 2 * (j / 2) + 1 := by omega
  have h1 : (step nba c x)[j]? =
      some ⟨rightChild nba c (⟨j / 2, hm⟩ : Fin c.arity) x,
        (c.rank ⟨j / 2, hm⟩ : ℕ)⟩ := by
    conv_lhs => rw [hj2]
    exact step_getElem?_rightChild nba c x ⟨j / 2, hm⟩
  obtain ⟨h', hget'⟩ := List.getElem?_eq_some_iff.mp h1
  have hEq : ((step nba c x)[j]'hj : PreEntry Q) =
      ((step nba c x)[j]'h' : PreEntry Q) := rfl
  rw [hEq, hget']

/-- **The nonempty-filter count is monotone in the take-bound (M4.4c, was 3
    inline copies inside `step_profile_mono`).** -/
lemma filter_count_mono (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (j₁ j₂ : ℕ) (hle : j₁ ≤ j₂) (_hlen₂ : j₂ < ps.length) :
    ((ps.take j₁).filter (·.s.Nonempty)).length
      ≤ ((ps.take j₂).filter (·.s.Nonempty)).length := by
  have htake : ps.take j₁ = (ps.take j₂).take j₁ := by
    rw [List.take_take, Nat.min_eq_left hle]
  calc ((ps.take j₁).filter (·.s.Nonempty)).length
      = (((ps.take j₂).take j₁).filter (·.s.Nonempty)).length := by rw [htake]
    _ ≤ ((ps.take j₂).filter (·.s.Nonempty)).length :=
      List.Sublist.length_le (List.Sublist.filter _
        (List.take_sublist j₁ (ps.take j₂)))

end LeanNbadet.Determinize
