/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Prune.Invariants

/-!
# Prune preservation: union, low ranks, and quiet ranks

## Contents
- `pruneWalk_union_backward` (the backward state-machine induction) and
  `prune_preserves_union`: prune keeps every state covered by a non-empty
  entry.
- `prune_preserves_low_rank_nonempty`: entries below `domRank` keep their rank.
- The quiet-rank filters (`filter_below_length_ge_of_quiet`,
  `normalize_rank_ge_of_quiet`, `normalize_rank_ge_count`).
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

section classical

attribute [local instance] Classical.propDecidable

private lemma pruneWalk_union_backward :
    ∀ (ps : PreSlice Q) (held : Option (PreEntry Q)) (trailing : List ℕ)
      (acc : PruneWalkResult Q),
    q ∈ (⋃ e ∈ acc.sliceRev, (e : PreEntry Q).s) ∪
      ((match held with | none => (∅ : Set Q) | some e => e.s) ∪
        (⋃ e ∈ ps, if e.s.Nonempty then (e : PreEntry Q).s else (∅ : Set Q))) →
    q ∈ (⋃ e ∈ (pruneWalk ps held trailing acc).sliceRev, (e : PreEntry Q).s) := by
  intro ps
  induction ps with
  | nil =>
    intro held trailing acc hq
    -- pruneWalk [] held trailing acc structurally depends on held:
    --   held = none → result = acc
    --   held = some e → result = {acc with sliceRev := ⟨e.s, _⟩ :: acc.sliceRev}
    -- Case on held to make the goal concrete, then destructure hq.
    cases held with
    | none =>
      -- hq: q ∈ ⋃ acc.s ∪ (∅ ∪ (⋃ [] if-non-empty .s))
      -- goal: q ∈ ⋃ acc.sliceRev .s
      -- Trivially: q ∈ ⋃ acc.s (from hq after destructuring the union)
      simp only [pruneWalk]
      have h3 : q ∈ (⋃ e ∈ acc.sliceRev, (e : PreEntry Q).s) ∨
                  False ∨
                  (q ∈ ⋃ e ∈ [], if e.s.Nonempty then (e : PreEntry Q).s else (∅ : Set Q)) := by
        simpa [Set.mem_union] using hq
      rcases h3 with hacc | hnone | hrest
      · exact hacc
      · exact absurd hnone (by simp)
      · -- q ∈ ⋃ [] .s — impossible (empty list of entries).
        simp only [Set.mem_iUnion] at hrest
        obtain ⟨e', he'mem, hq''⟩ := hrest
        exact absurd he'mem (by simp)
    | some e =>
      -- hq: q ∈ ⋃ acc.s ∪ (e.s ∪ (⋃ [] if-non-empty .s))
      -- goal: q ∈ ⋃ (⟨e.s, newRank⟩ :: acc.sliceRev) .s
      simp only [pruneWalk, Set.mem_iUnion]
      have h3 : q ∈ (⋃ e ∈ acc.sliceRev, (e : PreEntry Q).s) ∨
                  (q ∈ e.s) ∨
                  (q ∈ ⋃ e ∈ [], if e.s.Nonempty then (e : PreEntry Q).s else (∅ : Set Q)) := by
        simpa [Set.mem_union] using hq
      rcases h3 with hacc | hheld | hrest
      · -- q ∈ ⋃ acc.sliceRev .s → q ∈ ⋃ (⟨e.s,_⟩ :: acc.sliceRev) .s
        -- (the cons grows the union; q still in via acc.sliceRev membership)
        simp only [Set.mem_iUnion] at hacc ⊢
        obtain ⟨e', he'mem, hq'⟩ := hacc
        refine ⟨e', ?_, hq'⟩
        rw [List.mem_cons]
        exact Or.inr he'mem
      · -- q ∈ e.s → q ∈ ⋃ (⟨e.s,_⟩ :: acc.sliceRev) .s via the head element
        -- The goal after `simp only [pruneWalk, Set.mem_iUnion]` is:
        -- ∃ e', e' ∈ ⟨e.s,_⟩ :: acc.sliceRev ∧ q ∈ e'.s
        -- Provide the head element ⟨e.s, newRank⟩ itself.
        exact ⟨⟨e.s, (e.r :: trailing).minD e.r⟩, List.mem_cons_self, hheld⟩
      · -- q ∈ ⋃ [] .s — impossible (empty list of entries).
        simp only [Set.mem_iUnion] at hrest
        obtain ⟨e', he'mem, hq''⟩ := hrest
        exact absurd he'mem (by simp)
  | cons e rest ih =>
    intro held trailing acc hq
    by_cases he : e.s.Nonempty
    · -- e.s non-empty
      -- After simp only [pruneWalk, ite_eq_left he], the goal reduces to:
      --   q ∈ (⋃ e ∈ (pruneWalk rest held' [] acc').sliceRev, e.s)
      -- where held' and acc' depend on the previous held.
      cases held with
      | none =>
        -- Branch: hold e, recurse with held' = some e, trailing' = [],
        -- acc' := {acc with img += e.r} (sliceRev unchanged).
        -- hq (input): q ∈ ⋃ acc.s ∪ (∅ ∪ (⋃ (e::rest) if non-empty .s))
        -- Goal: q ∈ ⋃ (pruneWalk rest (some e) [] {acc with img += e.r}).sliceRev .s
        -- ih (some e) [] {acc with img += e.r} : q ∈ ⋃ acc.s ∪ e.s ∪ (⋃ rest ...) →
        --                                          q ∈ ⋃ result .s
        -- We need to massage hq to the ih precondition:
        --   hq' : q ∈ ⋃ acc.s ∪ (e.s ∪ (⋃ rest if non-empty .s))
        -- Since he : e.s.Nonempty, the (e::rest) if-non-empty union = e.s ∪ (⋃ rest ...)
        have hq' : q ∈ (⋃ e ∈ acc.sliceRev, (e : PreEntry Q).s) ∪
                    (e.s ∪ (⋃ e ∈ rest,
                        if e.s.Nonempty then (e : PreEntry Q).s else (∅ : Set Q))) := by
          have h := hq
          simp only [Set.mem_union] at h
          rcases h with hacc | hBC
          · exact Or.inl hacc
          · rcases hBC with hnone | hrest
            · exact absurd hnone (Set.mem_empty_iff_false q).mp
            · -- hrest : q ∈ (⋃ e' ∈ e :: rest, if e'.s.Nonempty then e'.s else ∅)
              -- Since he : e.s.Nonempty, this is q ∈ e.s ∪ (⋃ rest ...)
              rw [Set.mem_iUnion] at hrest
              obtain ⟨e', hrest⟩ := hrest
              rw [Set.mem_iUnion] at hrest
              obtain ⟨he'mem, hq''⟩ := hrest
              rw [List.mem_cons] at he'mem
              rcases he'mem with rfl | hrest'
              · -- e' = e, hq'' : q ∈ if e.s.Nonempty then e.s else ∅; he reduces to e.s
                simp only [ite_eq_left he] at hq''
                exact Or.inr (Or.inl hq'')
              · exact Or.inr (Or.inr (by simp only [Set.mem_iUnion]; exact ⟨e', hrest', hq''⟩))
        simp only [pruneWalk, ite_eq_left he]
        exact ih (some e) []
          { acc with imgAlphaHat := e.r :: acc.imgAlphaHat }
          hq'
      | some h =>
        -- Branch: emit ⟨h.s, newRank⟩ into acc, switch to holding e, trailing := [].
        -- After: acc'.sliceRev = ⟨h.s, _⟩ :: acc.sliceRev; held' = some e.
        -- ⋃ acc'.s = h.s ∪ ⋃ acc.s.
        -- ih needs: q ∈ (⋃ (⟨h.s,_⟩::acc.sliceRev) .s) ∪ (e.s ∪ (⋃ rest ...))
        -- hq: q ∈ ⋃ acc.s ∪ (h.s ∪ (⋃ (e::rest) if non-empty .s))
        --   = q ∈ ⋃ acc.s ∪ (h.s ∪ (e.s ∪ ⋃ rest ...))  [since e.s non-empty]
        have hq' : q ∈ (⋃ e ∈ ⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev,
                        (e : PreEntry Q).s) ∪
                    (e.s ∪ (⋃ e ∈ rest,
                        if e.s.Nonempty then (e : PreEntry Q).s else (∅ : Set Q))) := by
          rw [Set.mem_union, Set.mem_union] at hq
          rcases hq with hacc | hheld | hrest
          · -- q ∈ ⋃ acc.sliceRev .s → q ∈ ⋃ (⟨h.s,_⟩::acc.sliceRev) .s
            -- The new head entry ⟨h.s,_⟩.s = h.s, so the union only grew; q still in via acc.
            rw [Set.mem_iUnion] at hacc
            obtain ⟨e', hacc⟩ := hacc
            rw [Set.mem_iUnion] at hacc
            obtain ⟨he'mem, hq''⟩ := hacc
            -- Goal: q ∈ (⋃ e ∈ ⟨h.s,_⟩ :: acc.sliceRev, e.s) ∪ ...
            -- Provide the Or.inl (first component).
            refine Or.inl ?_
            simp only [Set.mem_iUnion]
            exact ⟨e', List.mem_cons_of_mem _ he'mem, hq''⟩
          · -- q ∈ h.s → q ∈ ⋃ (⟨h.s,_⟩::acc.sliceRev) .s via the new head entry
            refine Or.inl ?_
            simp only [Set.mem_iUnion]
            exact ⟨⟨h.s, (h.r :: trailing).minD h.r⟩, List.mem_cons_self, hheld⟩
          · -- q ∈ ⋃ (e::rest) if non-empty .s = q ∈ e.s ∪ (⋃ rest ...)  [since e.s non-empty]
            rw [Set.mem_iUnion] at hrest
            obtain ⟨e', hrest⟩ := hrest
            rw [Set.mem_iUnion] at hrest
            obtain ⟨he'mem, hq''⟩ := hrest
            rw [List.mem_cons] at he'mem
            rcases he'mem with rfl | hrest'
            · -- e' = e, q ∈ if e.s.Nonempty then e.s else ∅; he reduces to e.s
              simp only [ite_eq_left he] at hq''
              exact Or.inr (Or.inl hq'')
            · -- e' ∈ rest, q ∈ if e'.s.Nonempty then e'.s else ∅
              exact Or.inr (Or.inr (by simp only [Set.mem_iUnion]; exact ⟨e', hrest', hq''⟩))
        simp only [pruneWalk, ite_eq_left he]
        exact ih (some e) []
          { acc with sliceRev    := ⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev,
                      imgAlphaHat := e.r :: acc.imgAlphaHat }
          hq'
    · -- e.s empty: held/trailing/acc.sliceRev unchanged
      -- Branch: recurse with held, trailing growing, acc.sliceRev unchanged
      -- ih needs: q ∈ ⋃ acc.s ∪ (held.s ∪ (⋃ rest if non-empty .s))
      -- hq: q ∈ ⋃ acc.s ∪ (held.s ∪ (⋃ (e::rest) if non-empty .s))
      --   = q ∈ ⋃ acc.s ∪ (held.s ∪ (⋃ rest ...))  [since e.s empty, contributes ∅]
      -- Case split on held to make the goal concrete (avoid match-elaboration issues).
      cases held with
      | none =>
        -- ih precondition: q ∈ ⋃ acc.s ∪ (∅ ∪ (⋃ rest if-non-empty .s))
        --                    = q ∈ ⋃ acc.s ∪ (⋃ rest if-non-empty .s)
        have hq' : q ∈ (⋃ e ∈ acc.sliceRev, (e : PreEntry Q).s) ∪
                    ((∅ : Set Q) ∪
                      (⋃ e ∈ rest,
                        if e.s.Nonempty then (e : PreEntry Q).s else (∅ : Set Q))) := by
          rw [Set.mem_union, Set.mem_union] at hq
          rcases hq with hacc | hnone | hrest
          · exact Or.inl hacc
          · exact absurd hnone (Set.mem_empty_iff_false q).mp
          · rw [Set.mem_iUnion] at hrest
            obtain ⟨e', hrest⟩ := hrest
            rw [Set.mem_iUnion] at hrest
            obtain ⟨he'mem, hq''⟩ := hrest
            rw [List.mem_cons] at he'mem
            rcases he'mem with rfl | hrest'
            · simp only [ite_eq_right he] at hq''
              exact absurd hq'' (Set.mem_empty_iff_false q).mp
            · exact Or.inr (Or.inr (by simp only [Set.mem_iUnion]; exact ⟨e', hrest', hq''⟩))
        simp only [pruneWalk, ite_eq_right he]
        exact ih none (e.r :: trailing)
          { acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                      imgAlphaHat  := e.r :: acc.imgAlphaHat }
          hq'
      | some h =>
        -- ih precondition: q ∈ ⋃ acc.s ∪ (h.s ∪ (⋃ rest if-non-empty .s))
        have hq' : q ∈ (⋃ e ∈ acc.sliceRev, (e : PreEntry Q).s) ∪
                    (h.s ∪ (⋃ e ∈ rest,
                        if e.s.Nonempty then (e : PreEntry Q).s else (∅ : Set Q))) := by
          rw [Set.mem_union, Set.mem_union] at hq
          rcases hq with hacc | hheld | hrest
          · exact Or.inl hacc
          · exact Or.inr (Or.inl hheld)
          · rw [Set.mem_iUnion] at hrest
            obtain ⟨e', hrest⟩ := hrest
            rw [Set.mem_iUnion] at hrest
            obtain ⟨he'mem, hq''⟩ := hrest
            rw [List.mem_cons] at he'mem
            rcases he'mem with rfl | hrest'
            · simp only [ite_eq_right he] at hq''
              exact absurd hq'' (Set.mem_empty_iff_false q).mp
            · exact Or.inr (Or.inr (by simp only [Set.mem_iUnion]; exact ⟨e', hrest', hq''⟩))
        simp only [pruneWalk, ite_eq_right he]
        exact ih (some h) (e.r :: trailing)
          { acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                      imgAlphaHat  := e.r :: acc.imgAlphaHat }
          hq'

/-- `prune` preserves union of `.s` fields for non-empty entries.

    If `q ∈ e.s` for some `e ∈ ps` (and `q` witnesses non-emptiness), then
    `q` is in some `.s` of the pruned slice, because the entry containing `q`
    is non-empty (witnessed by `q` itself) and survives prune.

    *Thesis meaning (for Anton):* empty sets are dropped by prune, but
    non-empty sets survive. If a state `q` is in some set, that set is
    non-empty, so it survives, and `q` is still in some set of the result.

    *Proof:* `pruneWalk_union_backward` (private lemma above) generalized over
    `held`, `trailing`, `acc`; here we instantiate with `held = none`,
    `trailing = []`, `acc = ⟨[], [], []⟩` (matching `prune`'s definition).
    The input hypothesis `q ∈ ⋃ e ∈ ps, e.s` implies (via the non-emptiness
    witness `q`) that `q ∈ ⋃ e ∈ ps, if e.s.Nonempty then e.s else ∅`, and
    the two other union components are empty by initialization. -/
lemma prune_preserves_union (ps : PreSlice Q)
    [Fintype Q]
    (hq : q ∈ ⋃ e ∈ ps, (e : PreEntry Q).s) :
    q ∈ ⋃ e ∈ (prune ps).slice, (e : PreEntry Q).s := by
  -- Instantiate pruneWalk_union_backward with the initial configuration:
  --   held = none, trailing = [], acc = ⟨[], [], []⟩
  -- pruneWalk ps none [] ⟨[], [], []⟩
  -- Backward lemma: q ∈ ⋃ acc.s ∪ held.s ∪ (⋃ ps if-non-empty-then-s-else-∅) →
  --                 q ∈ ⋃ result.sliceRev .s
  -- With acc = ⟨[], [], []⟩, held = none:
  --   q ∈ ∅ ∪ ∅ ∪ (⋃ ps if non-empty then .s else ∅)
  --   = q ∈ (⋃ ps if non-empty then .s else ∅)
  -- Since q ∈ ⋃ ps .s, there exists e ∈ ps with q ∈ e.s, so e.s.Nonempty
  -- (witnessed by q), hence q is in the "if non-empty then .s else ∅" union.
  have hne : q ∈ (⋃ e ∈ ps, if e.s.Nonempty then (e : PreEntry Q).s else (∅ : Set Q)) := by
    simp only [Set.mem_iUnion] at hq ⊢
    obtain ⟨e, he_ps, hq_e⟩ := hq
    refine ⟨e, he_ps, ?_⟩
    rw [ite_eq_left ⟨q, hq_e⟩]
    exact hq_e
  have hback : q ∈ (⋃ e ∈ (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev,
                      (e : PreEntry Q).s) :=
    pruneWalk_union_backward ps none [] ⟨[], [], []⟩
      (Or.inr (Or.inr hne))
  -- (prune ps).slice = (pruneWalk ps none [] ⟨[],[],[]⟩).sliceRev.reverse
  -- iUnion over .reverse = iUnion over original (since order doesn't matter for ⋃).
  -- Use: q ∈ ⋃ e ∈ l, e.s ↔ ∃ e ∈ l, q ∈ e.s (Set.mem_iUnion).
  -- For reverse: e ∈ l.reverse ↔ e ∈ l (List.mem_reverse).
  rw [show (prune ps).slice =
        (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse from rfl]
  simp only [Set.mem_iUnion] at hback
  simp only [Set.mem_iUnion]
  obtain ⟨e, he_rev, hq_e⟩ := hback
  refine ⟨e, ?_, hq_e⟩
  exact List.mem_reverse.mpr he_rev

/-- **Prune preserves low-rank non-empty entries (hmono Gap 2: prune k-cut
    preservation, det:1479–1496).** If a non-empty entry `e` has rank `r` strictly
    below `domRank`, then `e` survives `prune` with its rank UNCHANGED (not
    consolidated to a smaller value).

    *Proof:* By `nonempty_entry_survives_prune_rank_le`, `e` survives with rank
    `≤ r`. If the surviving rank `r'` is strictly less than `r`, then
    `consolidated_lt_original_in_ranksAtEmpty` puts `r'` in `ranksAtEmpty`, hence
    `r'` is green (`green_iff_in_slice_and_ranksAtEmpty`), so `domRank ≤ r'`
    (`domRank_le_of_green`) — contradicting `r' < r < domRank`. So `r' = r`. -/
lemma prune_preserves_low_rank_nonempty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (e : PreEntry Q) (he : e ∈ ps) (hne : e.s.Nonempty)
    (hunique : ∀ e' ∈ ps, e'.s = e.s → e'.r = e.r)
    (hr_lt : e.r < (prune ps).domRank) :
    ∃ e' ∈ (prune ps).slice, e'.s = e.s ∧ e'.r = e.r := by
  obtain ⟨e', he'_mem, he'_s, he'_le⟩ :=
    nonempty_entry_survives_prune_rank_le ps e he hne
  by_cases heq : e'.r = e.r
  · exact ⟨e', he'_mem, he'_s, heq⟩
  have h_lt : e'.r < e.r := by omega
  have hr_witness : ∃ e'' ∈ (prune ps).slice, e''.s = e.s ∧ e''.r = e'.r :=
    ⟨e', he'_mem, he'_s, rfl⟩
  have h_in_empty : e'.r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty :=
    consolidated_lt_original_in_ranksAtEmpty ps e he hne hunique e'.r hr_witness heq
  have hr_slice : e'.r ∈ (prune ps).slice.map (·.r) := by
    simp only [List.mem_map]
    exact ⟨e', he'_mem, rfl⟩
  have h_green : e'.r ∈ (prune ps).green :=
    (green_iff_in_slice_and_ranksAtEmpty ps e'.r).mpr ⟨hr_slice, h_in_empty⟩
  have hdom := domRank_le_of_green ps e'.r h_green
  omega

/-- **The quiet-values pigeonhole (M4.4c δ-phase):** if every value `v < k`
    occurs somewhere in the slice and the value at `z` is `≥ k`, then at
    least `k` entries have rank strictly below the value at `z`. -/
lemma filter_below_length_ge_of_quiet (s : PreSlice Q)
    [Fintype Q]
    [_dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (k : ℕ) (z : ℕ) (hz : z < s.length)
    (hquiet : ∀ v : ℕ, v < k → v ∈ s.map (·.r))
    (hval : k ≤ (s[z]'hz).r) :
    k ≤ (s.filter (fun e => e.r < (s[z]'hz).r)).length := by
  -- the k quiet values sit strictly below the slice value at z
  have h_sub : ∀ v ∈ Finset.range k,
      v ∈ (s.filter (fun e => e.r < (s[z]'hz).r)).map (·.r) := by
    intro v hv
    have hvk : v < k := Finset.mem_range.mp hv
    obtain ⟨e', he'_mem, he'_r⟩ := List.mem_map.mp (hquiet v hvk)
    refine List.mem_map.mpr ⟨e', ?_, he'_r⟩
    refine List.mem_filter.mpr ⟨he'_mem, ?_⟩
    have hltv : e'.r < (s[z]'hz).r := by omega
    rw [decide_eq_true_iff.mpr hltv]
  have hrange : (Finset.range k).card = k := Finset.card_range k
  have hcard : (Finset.range k).card ≤
      ((s.filter (fun e => e.r < (s[z]'hz).r)).map (·.r)).toFinset.card := by
    refine Finset.card_le_card ?_
    intro v hv
    exact List.mem_toFinset.mpr (h_sub v hv)
  have hcard2 : ((s.filter (fun e => e.r < (s[z]'hz).r)).map (·.r)).toFinset.card
      ≤ ((s.filter (fun e => e.r < (s[z]'hz).r)).map (·.r)).length :=
    List.toFinset_card_le _
  have hmaplen : ((s.filter (fun e => e.r < (s[z]'hz).r)).map (·.r)).length
      = (s.filter (fun e => e.r < (s[z]'hz).r)).length := by simp
  omega

/-- **The dense-rank floor from the quiet names (M4.4c, the hardened seam-floor
    core — no old-component density anywhere):** in a pre-slice with
    pairwise-distinct ranks, if the value at position `z` is `≥ k` and every
    value `v < k` occurs somewhere in the slice, then the dense-normalized
    rank at `z` is `≥ k` — there are `k` distinct values strictly below. -/
lemma normalize_rank_ge_of_quiet (s : PreSlice Q)
    [Fintype Q]
    [_dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h_inj : ∀ (a b : ℕ) (ha : a < s.length) (hb : b < s.length), a ≠ b →
      (s[a]'ha).r ≠ (s[b]'hb).r)
    (k : ℕ) (z : ℕ) (hz : z < s.length)
    (hquiet : ∀ v : ℕ, v < k → v ∈ s.map (·.r))
    (hval : k ≤ (s[z]'hz).r) :
    k ≤ ((normalize s)[z]'(by rw [normalize_length]; exact hz)).r := by
  have h_len := filter_below_length_ge_of_quiet s k z hz hquiet hval
  have h_count := normalize_dense_rank_eq_count s h_inj z hz
  rw [h_count]
  exact h_len

/-- **The dense-rank lower bound by the below-count (M4.4c δ-phase, the
    duplicate-tolerant form of `normalize_dense_rank_eq_count`):** the dense
    rank at `i` is at least the number of entries with strictly smaller rank
    (the tie term only adds).  Holds unconditionally — no injectivity. -/
lemma normalize_rank_ge_count (ps : PreSlice Q)
    [_dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (i : ℕ) (hi : i < ps.length) :
    (ps.filter (fun e' => e'.r < (ps[i]'hi).r)).length ≤
      ((normalize ps)[i]'(by rw [normalize_length ps]; exact hi)).r := by
  simp only [normalize, List.getElem_mapIdx]
  omega


end classical

end LeanNbadet.Determinize
