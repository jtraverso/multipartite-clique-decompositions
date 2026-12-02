/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.Extremal

/-!
# Proposition 3.1: the extremal graphs and lower bounds on the thresholds

For `(r + 1) q < 2 m` the graph `G_q = xGraph r m q` has no fractional `K_r`-decomposition,
since every `r`-clique uses an edge of `H_q` and `e(G_q) > C(r, 2) e(H_q)`. Every `K_r`-packing
leaves at least `r (r - 1) (r - 2) n (2 m - (r + 1) q) / 4` edges uncovered, `n = (r - 1) m`.
-/

@[expose] public section

open SimpleGraph Finset

namespace BKLOTGen

lemma xGraph_isDenseDivisible {r m q : ℕ} (hq : q ≤ m) {δ : ℝ}
    (hδ : δ * ((r - 1) * m : ℕ) ≤ ((r - 2) * m + q : ℕ)) :
    IsDenseDivisible (xGraph r m q) Prod.fst ((r - 1) * m) δ := by
  refine ⟨xGraph_partite, fun v i j hi hj => ?_, fun i => ?_, fun v i hi => ?_⟩
  · unfold degTo
    rw [xGraph_degTo' hq v hi, xGraph_degTo' hq v hj]
  · have : ({v : XV r m | v.1 = i} : Finset _) = {i} ×ˢ univ := by ext ⟨a, x⟩; simp [eq_comm]
    rw [this, card_product, card_singleton, one_mul, card_univ]; simp
  · rw [xGraph_degTo hq v hi]; exact hδ

/-- Real form of the edge counts. -/
lemma xGraph_counts_real {r m q : ℕ} (hr : 3 ≤ r) (hq : q ≤ m) :
    (2 * #(xGraph r m q).edgeFinset : ℝ) =
        r * ((r - 1) * m) * ((r - 1) * ((r - 2) * m + q)) ∧
      (2 * #(xH r m q).edgeFinset : ℝ) = r * ((r - 1) * m) * ((r - 1) * q) := by
  have e1 := congrArg (fun x : ℕ => (x : ℝ)) (two_mul_card_edge_xGraph (r := r) hq)
  have e2 := congrArg (fun x : ℕ => (x : ℝ)) (two_mul_card_edge_xH (r := r) hq)
  have c1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have c2 : ((r - 2 : ℕ) : ℝ) = r - 2 := by rw [Nat.cast_sub (by omega)]; simp
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, c1, c2] at e1 e2
  exact ⟨e1, e2⟩

lemma choose_two_real (r : ℕ) (hr : 1 ≤ r) : (r.choose 2 : ℝ) = r * (r - 1) / 2 := by
  rw [Nat.cast_choose_two]

/-- **No fractional decomposition** of `G_q` when `(r + 1) q < 2 m`. -/
lemma xGraph_not_frac {r m q : ℕ} (hr : 3 ≤ r) (hq : (r + 1) * q < 2 * m) :
    ¬ ∃ w, IsFracCliqueDecomp r (xGraph r m q) w := by
  rintro ⟨w, hw⟩
  have hqm : q ≤ m := by nlinarith
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h] at hq
    · exact h
  have hle := card_edge_le_of_frac hw xH_edge_subset (clique_has_xH_edge (by omega))
  obtain ⟨e1, e2⟩ := xGraph_counts_real hr hqm
  rw [choose_two_real r (by omega)] at hle
  have hR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hQ : ((r : ℝ) + 1) * q < 2 * m := by exact_mod_cast hq
  -- `2 e(G) ≤ r (r - 1) e(H)`
  have h2 : (2 * #(xGraph r m q).edgeFinset : ℝ) ≤
      r * (r - 1) / 2 * (2 * #(xH r m q).edgeFinset) := by nlinarith
  rw [e1, e2] at h2
  have hN : (0 : ℝ) < r * ((r - 1) * m) * (r - 1) := by
    have : (0 : ℝ) < r - 1 := by linarith
    positivity
  have h3 : (r : ℝ) * ((r - 1) * m) * (r - 1) * ((r - 2) * m + q) ≤
      (r : ℝ) * ((r - 1) * m) * (r - 1) * (r * (r - 1) / 2 * q) := by linarith
  have h4 := le_of_mul_le_mul_left h3 hN
  -- `(r - 2) m + q ≤ r (r - 1) q / 2` gives `2 m ≤ (r + 1) q`
  have h5 := mul_lt_mul_of_pos_left hQ (by linarith : (0 : ℝ) < r - 2)
  nlinarith

/-- **Packing bound** for `G_q`. -/
lemma xGraph_uncovered {r m q : ℕ} (hr : 3 ≤ r) (hq : q ≤ m)
    {D : Finset (Finset (XV r m))} (hDc : D ⊆ (xGraph r m q).cliqueFinset r)
    (hDp : ∀ s ∈ D, ∀ t ∈ D, s ≠ t → #(s ∩ t) ≤ 1) :
    (r : ℝ) * (r - 1) * (r - 2) * ((r - 1) * m) / 4 * (2 * m - (r + 1) * q) ≤
      #((xGraph r m q).edgeFinset.filter fun e => ∀ t ∈ D, e ∉ edgesIn (xGraph r m q) t) := by
  obtain ⟨e1, e2⟩ := xGraph_counts_real hr hq
  have hG : (#(xGraph r m q).edgeFinset : ℝ) =
      r * ((r - 1) * m) * ((r - 1) * ((r - 2) * m + q)) / 2 := by linarith only [e1]
  have hH : (#(xH r m q).edgeFinset : ℝ) = r * ((r - 1) * m) * ((r - 1) * q) / 2 := by
    linarith only [e2]
  have key : (r : ℝ) * (r - 1) * (r - 2) * ((r - 1) * m) / 4 * (2 * m - (r + 1) * q) =
      #(xGraph r m q).edgeFinset - r.choose 2 * #(xH r m q).edgeFinset := by
    rw [hG, hH, choose_two_real r (by omega)]; ring
  rw [key]
  exact card_uncovered_ge (G := xGraph r m q) (Hs := (xH r m q).edgeFinset) hDc hDp
    (clique_has_xH_edge (by omega))

/-- Nat division facts for the choice of `q`. -/
lemma q_facts (r m L : ℕ) (hL : L ≤ 2 * m) :
    (r + 1) * ((2 * m - L) / (r + 1)) + L ≤ 2 * m ∧
      2 * m ≤ (r + 1) * ((2 * m - L) / (r + 1)) + L + r := by
  have h1 := Nat.mod_add_div (2 * m - L) (r + 1)
  have h2 := Nat.mod_lt (2 * m - L) (Nat.succ_pos r)
  generalize (r + 1) * ((2 * m - L) / (r + 1)) = X at h1 ⊢
  generalize (2 * m - L) % (r + 1) = R at h1 h2
  omega

/-- The extremal family: for `δ < 1 - 1/(r+1)` and every `n₀` there are `m` and `q` with
`n = (r - 1) m ≥ n₀`, `G_q` dense and `K_r`-divisible above `δ + ε`, and without fractional
decomposition. -/
lemma exists_bad_frac {r : ℕ} (hr : 3 ≤ r) {δ ε : ℝ} (hε : 0 < ε)
    (hδε : δ + ε = 1 - 1 / ((r : ℝ) + 1) - ε) (n₀ : ℕ) :
    ∃ m q : ℕ, n₀ ≤ (r - 1) * m ∧ IsDenseDivisible (xGraph r m q) Prod.fst ((r - 1) * m) (δ + ε) ∧
      ¬ ∃ w, IsFracCliqueDecomp r (xGraph r m q) w := by
  set m := n₀ + ⌈1 / ε⌉₊ + 1 with hm
  set q := (2 * m - 1) / (r + 1) with hqdef
  obtain ⟨f1, f2⟩ := q_facts r m 1 (by omega)
  rw [← hqdef] at f1 f2
  have hqlt : (r + 1) * q < 2 * m := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) f1
  have hqm : q ≤ m := by nlinarith
  refine ⟨m, q, ?_, xGraph_isDenseDivisible hqm ?_, xGraph_not_frac hr hqlt⟩
  · have : m ≤ (r - 1) * m := Nat.le_mul_of_pos_left m (by omega)
    exact le_trans (by omega : n₀ ≤ m) this
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 3 := ⟨r - 3, by omega⟩
    have h1 : s + 3 - 1 = s + 2 := by omega
    have h2 : s + 3 - 2 = s + 1 := by omega
    rw [h1, h2, hδε]
    have hS : (0 : ℝ) ≤ s := by positivity
    have hMε : 1 ≤ ε * m := by
      have hc : (1 / ε) ≤ (m : ℝ) := by
        have := Nat.le_ceil (1 / ε)
        have : (⌈1 / ε⌉₊ : ℝ) ≤ m := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ m)
        linarith
      rwa [div_le_iff₀ hε, mul_comm] at hc
    have hF : (2 * m : ℝ) ≤ ((s : ℝ) + 4) * q + 1 + (s + 3) := by
      have h' : (((2 * m : ℕ)) : ℝ) ≤ (((s + 3 + 1) * q + 1 + (s + 3) : ℕ) : ℝ) := by
        exact_mod_cast f2
      push_cast at h'; linarith
    push_cast
    have hpos : (0 : ℝ) < (s : ℝ) + 3 + 1 := by positivity
    have e : (1 : ℝ) - 1 / ((s : ℝ) + 3 + 1) - ε =
        ((s : ℝ) + 3 - ε * ((s : ℝ) + 3 + 1)) / ((s : ℝ) + 3 + 1) := by
      field_simp <;> ring
    rw [e, div_mul_eq_mul_div, div_le_iff₀ hpos]
    have hM0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [mul_le_mul_of_nonneg_left hMε
      (by positivity : (0 : ℝ) ≤ ((s : ℝ) + 4) * ((s : ℝ) + 2)), mul_nonneg hS hS]

/-- **Proposition 3.1, fractional threshold**: `FracThresholdLE r δ → 1 - 1/(r+1) ≤ δ`. -/
theorem fracThreshold_lower {r : ℕ} (hr : 3 ≤ r) {δ : ℝ} (h : FracThresholdLE r δ) :
    1 - 1 / ((r : ℝ) + 1) ≤ δ := by
  by_contra hlt
  push_neg at hlt
  set ε := (1 - 1 / ((r : ℝ) + 1) - δ) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨n₀, hn₀⟩ := h ε hε0
  obtain ⟨m, q, hn, hD, hnf⟩ := exists_bad_frac (δ := δ) hr hε0 (by rw [hε]; ring) n₀
  exact hnf (hn₀ _ _ _ _ hn hD)

/-- **Proposition 3.1, decomposition threshold**: `Cor16 r δ → 1 - 1/(r+1) ≤ δ`. -/
theorem cor16_lower {r : ℕ} (hr : 3 ≤ r) {δ : ℝ} (h : Cor16 r δ) :
    1 - 1 / ((r : ℝ) + 1) ≤ δ := by
  by_contra hlt
  push_neg at hlt
  set ε := (1 - 1 / ((r : ℝ) + 1) - δ) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨n₀, hn₀⟩ := h ε hε0
  obtain ⟨m, q, hn, hD, hnf⟩ := exists_bad_frac (δ := δ) hr hε0 (by rw [hε]; ring) n₀
  obtain ⟨D, hDd⟩ := hn₀ _ _ _ _ hn hD
  exact hnf ⟨_, isFracCliqueDecomp_of_isCliqueDecomp hDd⟩

end BKLOTGen
