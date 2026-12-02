/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.Greedy
public import BKLOTGen.Complete

/-!
# Completing partial mutually orthogonal Latin squares (Section 3.2)

The partial squares `L : Fin k → Fin n → Fin n → Option (Fin n)` give, for every non-empty cell
`c = (i, j)`, a partial clique `g₀ c` of `K_{k+2}(n)`: row `i`, column `j`, and the symbols of the
cell. Distinct cells share at most one vertex (`agree_init`), by the Latin and orthogonality
conditions. The greedy extension (`greedy`) completes the partial cliques, and the completion step
(`mols_of_decomp`) finishes with a `K_{k+2}`-decomposition of the complement.
-/

@[expose] public section

open SimpleGraph Finset

namespace BKLOTGen

variable {k n : ℕ}

/-- The non-empty cells. -/
def cells (L : Fin k → Fin n → Fin n → Option (Fin n)) : Finset (Fin n × Fin n) :=
  {c | ∃ m, (L m c.1 c.2).isSome}

/-- The partial clique of a cell: row, column and the symbols placed in the cell. -/
def g₀ (L : Fin k → Fin n → Fin n → Option (Fin n)) (c : Fin n × Fin n) (a : Fin (k + 2)) :
    Option (Fin n) :=
  if a = rowP k then some c.1 else if a = colP k then some c.2 else
    if h : (a : ℕ) < k then L ⟨a, h⟩ c.1 c.2 else none

lemma g₀_row (L : Fin k → Fin n → Fin n → Option (Fin n)) (c : Fin n × Fin n) :
    g₀ L c (rowP k) = some c.1 := by simp [g₀]

lemma g₀_col (L : Fin k → Fin n → Fin n → Option (Fin n)) (c : Fin n × Fin n) :
    g₀ L c (colP k) = some c.2 := by simp [g₀, (rowP_ne_colP k).symm]

lemma g₀_sym (L : Fin k → Fin n → Fin n → Option (Fin n)) (c : Fin n × Fin n) (m : Fin k) :
    g₀ L c (symP m) = L m c.1 c.2 := by
  unfold g₀
  rw [if_neg (symP_ne_rowP m), if_neg (symP_ne_colP m), dif_pos (by simp [symP])]
  rfl

lemma part_cases (a : Fin (k + 2)) : a = rowP k ∨ a = colP k ∨ ∃ m : Fin k, a = symP m := by
  rcases a with ⟨a, ha⟩
  by_cases h1 : a = k
  · left; simp [rowP, h1]
  · by_cases h2 : a = k + 1
    · right; left; simp [colP, h2]
    · right; right; exact ⟨⟨a, by omega⟩, rfl⟩

/-- Two distinct non-empty cells agreeing in two distinct parts are equal. -/
lemma cell_eq_of_two {L : Fin k → Fin n → Fin n → Option (Fin n)} (hL : IsPartialMOLS L)
    {c c' : Fin n × Fin n} {a b : Fin (k + 2)} (hab : a ≠ b)
    (ha : (g₀ L c a).isSome ∧ g₀ L c a = g₀ L c' a)
    (hb : (g₀ L c b).isSome ∧ g₀ L c b = g₀ L c' b) : c = c' := by
  obtain ⟨hrow, hcol, horth⟩ := hL
  -- the generic case analysis, for an ordered pair
  have key : ∀ a b : Fin (k + 2), a ≠ b → ((g₀ L c a).isSome ∧ g₀ L c a = g₀ L c' a) →
      ((g₀ L c b).isSome ∧ g₀ L c b = g₀ L c' b) →
      (a = rowP k ∨ (a = colP k ∧ b ≠ rowP k) ∨
        ∃ m, a = symP m ∧ ∃ m', b = symP m') → c = c' := by
    intro a b hab ha hb hcase
    rcases hcase with rfl | ⟨rfl, hbr⟩ | ⟨m, rfl, m', rfl⟩
    · rw [g₀_row, g₀_row, Option.some.injEq] at ha
      rcases part_cases b with rfl | rfl | ⟨m, rfl⟩
      · exact absurd rfl hab
      · rw [g₀_col, g₀_col, Option.some.injEq] at hb
        exact Prod.ext ha.2 hb.2
      · rw [g₀_sym, g₀_sym] at hb
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hb.1
        have h' := hb.2; rw [hs] at h'
        rw [ha.2] at hs
        exact Prod.ext ha.2 (hrow m c'.1 c.2 c'.2 s hs h'.symm)
    · rw [g₀_col, g₀_col, Option.some.injEq] at ha
      rcases part_cases b with rfl | rfl | ⟨m, rfl⟩
      · exact absurd rfl hbr
      · exact absurd rfl hab
      · rw [g₀_sym, g₀_sym] at hb
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hb.1
        have h' := hb.2; rw [hs] at h'
        rw [ha.2] at hs
        exact Prod.ext (hcol m c.1 c'.1 c'.2 s hs h'.symm) ha.2
    · rw [g₀_sym, g₀_sym] at ha hb
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 ha.1
      obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 hb.1
      have h1 := ha.2; rw [hs] at h1
      have h2 := hb.2; rw [hs'] at h2
      have hm : m ≠ m' := fun e => hab (by rw [e])
      obtain ⟨e1, e2⟩ := horth m m' hm c.1 c.2 c'.1 c'.2 s s' hs h1.symm hs' h2.symm
      exact Prod.ext e1 e2
  rcases part_cases a with rfl | rfl | ⟨m, rfl⟩
  · exact key _ b hab ha hb (Or.inl rfl)
  · rcases part_cases b with rfl | rfl | ⟨m', rfl⟩
    · exact key _ _ hab.symm hb ha (Or.inl rfl)
    · exact absurd rfl hab
    · exact key _ _ hab ha hb (Or.inr (Or.inl ⟨rfl, symP_ne_rowP m'⟩))
  · rcases part_cases b with rfl | rfl | ⟨m', rfl⟩
    · exact key _ _ hab.symm hb ha (Or.inl rfl)
    · exact key _ _ hab.symm hb ha (Or.inr (Or.inl ⟨rfl, symP_ne_rowP m⟩))
    · exact key _ _ hab ha hb (Or.inr (Or.inr ⟨m, rfl, m', rfl⟩))

lemma agree_init {L : Fin k → Fin n → Fin n → Option (Fin n)} (hL : IsPartialMOLS L) :
    Agree (cells L) (g₀ L) := by
  intro c _ c' _ hne
  refine card_le_one.2 fun a ha b hb => ?_
  by_contra hab
  simp only [agreeSet, mem_filter, mem_univ, true_and] at ha hb
  exact hne (cell_eq_of_two hL hab ha hb)

lemma use_init_row (L : Fin k → Fin n → Fin n → Option (Fin n)) (x : Fin n) :
    use (cells L) (g₀ L) (rowP k) x = #{j | ∃ m, (L m x j).isSome} := by
  unfold use
  refine card_nbij' (fun c => c.2) (fun j => (x, j)) ?_ ?_ ?_ ?_
  · intro c hc
    rw [mem_coe, mem_filter] at hc
    rw [mem_coe, mem_filter]
    have h2 := hc.2; rw [g₀_row, Option.some.injEq] at h2
    have h1 := hc.1; simp only [cells, mem_filter, mem_univ, true_and] at h1
    refine ⟨mem_univ _, ?_⟩
    rw [← h2]; exact h1
  · intro j hj
    rw [mem_coe, mem_filter] at hj
    rw [mem_coe, mem_filter]
    refine ⟨?_, g₀_row L _⟩
    simp only [cells, mem_filter, mem_univ, true_and]; exact hj.2
  · intro c hc
    rw [mem_coe, mem_filter] at hc
    have h2 := hc.2; rw [g₀_row, Option.some.injEq] at h2
    exact Prod.ext h2.symm rfl
  · intro j _; rfl

lemma use_init_col (L : Fin k → Fin n → Fin n → Option (Fin n)) (x : Fin n) :
    use (cells L) (g₀ L) (colP k) x = #{i | ∃ m, (L m i x).isSome} := by
  unfold use
  refine card_nbij' (fun c => c.1) (fun i => (i, x)) ?_ ?_ ?_ ?_
  · intro c hc
    rw [mem_coe, mem_filter] at hc
    rw [mem_coe, mem_filter]
    have h2 := hc.2; rw [g₀_col, Option.some.injEq] at h2
    have h1 := hc.1; simp only [cells, mem_filter, mem_univ, true_and] at h1
    refine ⟨mem_univ _, ?_⟩
    rw [← h2]; exact h1
  · intro i hi
    rw [mem_coe, mem_filter] at hi
    rw [mem_coe, mem_filter]
    refine ⟨?_, g₀_col L _⟩
    simp only [cells, mem_filter, mem_univ, true_and]; exact hi.2
  · intro c hc
    rw [mem_coe, mem_filter] at hc
    have h2 := hc.2; rw [g₀_col, Option.some.injEq] at h2
    exact Prod.ext rfl h2.symm
  · intro i _; rfl

lemma use_init_sym (L : Fin k → Fin n → Fin n → Option (Fin n)) (m : Fin k) (x : Fin n) :
    use (cells L) (g₀ L) (symP m) x = #{p : Fin n × Fin n | L m p.1 p.2 = some x} := by
  unfold use
  congr 1
  ext c
  simp only [cells, mem_filter, mem_univ, true_and, g₀_sym]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨⟨m, by simp [h]⟩, h⟩

lemma use_init_le {L : Fin k → Fin n → Fin n → Option (Fin n)} {b : ℝ} (hU : MOLSUsageLE L b)
    (a : Fin (k + 2)) (x : Fin n) : (use (cells L) (g₀ L) a x : ℝ) ≤ b := by
  obtain ⟨h1, h2, h3⟩ := hU
  rcases part_cases a with rfl | rfl | ⟨m, rfl⟩
  · rw [use_init_row]; exact h1 x
  · rw [use_init_col]; exact h2 x
  · rw [use_init_sym]; exact h3 m x

lemma card_cells_le {L : Fin k → Fin n → Fin n → Option (Fin n)} {b : ℝ} (hU : MOLSUsageLE L b) :
    (#(cells L) : ℝ) ≤ n * b := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  push_cast
  calc ∑ i, (#({c ∈ cells L | c.1 = i} : Finset _) : ℝ) ≤ ∑ _i : Fin n, b := by
        refine sum_le_sum fun i _ => ?_
        have := use_init_le hU (rowP k) i
        unfold use at this
        simpa [g₀_row] using this
    _ = n * b := by simp

/-- **Finishing**: a completion `g` of the partial cliques, pairwise sharing at most one vertex,
with all usages at most `θ`, and a `K_{k+2}`-decomposition of every dense divisible graph on
`Fin (k+2) × Fin n`, give the completion of the partial squares. -/
lemma finish {L : Fin k → Fin n → Fin n → Option (Fin n)} {g : Fin n × Fin n → Fin (k + 2) →
    Option (Fin n)} (hE : Ext (g₀ L) g) (hA : Agree (cells L) g)
    (htot : ∀ c ∈ cells L, ∀ a, (g c a).isSome) {θ : ℕ}
    (hU : ∀ a x, use (cells L) g a x ≤ θ) {δ' : ℝ} (hdeg : δ' * n ≤ n - θ)
    (hcor : ∀ G : SimpleGraph (Fin (k + 2) × Fin n), ∀ [DecidableRel G.Adj],
      IsDenseDivisible G Prod.fst n δ' → ∃ D, IsCliqueDecomp (k + 2) G D) :
    ∃ T : Fin k → Fin n → Fin n → Fin n, IsMOLS T ∧ ∀ m i j s, L m i j = some s → T m i j = s := by
  let C := cells L
  let f : Fin n × Fin n → Fin (k + 2) → Fin n := fun c a => (g c a).getD c.1
  have hf : ∀ c ∈ C, ∀ a, g c a = some (f c a) := by
    intro c hc a
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (htot c hc a)
    simp [f, hy]
  have hF : FAgree C f := by
    intro c hc c' hc' hne a b hab h1 h2
    have hsub : ({a, b} : Finset (Fin (k + 2))) ⊆ agreeSet g c c' := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      simp only [agreeSet, mem_filter, mem_univ, true_and]
      rcases hv with rfl | rfl
      · rw [hf c hc, hf c' hc', h1]; simp
      · rw [hf c hc, hf c' hc', h2]; simp
    have := (card_le_card hsub).trans (hA c hc c' hc' hne)
    rw [card_pair hab] at this
    omega
  have hUf : ∀ a x, #{c ∈ C | f c a = x} ≤ θ := by
    intro a x
    refine le_trans (le_of_eq ?_) (hU a x)
    unfold use; congr 1; ext c
    simp only [mem_filter]
    constructor
    · rintro ⟨hc, h⟩; exact ⟨hc, by rw [hf c hc a, h]⟩
    · rintro ⟨hc, h⟩; rw [hf c hc a, Option.some.injEq] at h; exact ⟨hc, h⟩
  obtain ⟨D, hD⟩ := hcor (compG C f) (compG_isDenseDivisible hF hUf hdeg)
  obtain ⟨T, hT, hTf⟩ := mols_of_decomp hF hD
  refine ⟨T, hT, fun m i j s hs => ?_⟩
  have hc : (i, j) ∈ C := by
    simp only [C, cells, mem_filter, mem_univ, true_and]; exact ⟨m, by simp [hs]⟩
  have hfr : f (i, j) (rowP k) = i := by
    have := hE _ _ _ (g₀_row L (i, j)); rw [hf _ hc] at this; exact Option.some.inj this
  have hfc : f (i, j) (colP k) = j := by
    have := hE _ _ _ (g₀_col L (i, j)); rw [hf _ hc] at this; exact Option.some.inj this
  have hfs : f (i, j) (symP m) = s := by
    have := hE _ _ _ ((g₀_sym L (i, j) m).trans hs); rw [hf _ hc] at this
    exact Option.some.inj this
  have := hTf (i, j) hc m
  rwa [hfr, hfc, hfs] at this

end BKLOTGen
