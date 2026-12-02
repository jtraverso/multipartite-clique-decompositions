/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.Thresholds

/-!
# Proposition 3.1: the approximate decomposition threshold

`δ̂^η_{K_r} ≥ 1 - 1/(r+1) - η` for `0 < η ≤ 1`: with `n = (r - 1) m` and `2 m - (r + 1) q` just
above `4 η m / 3`, the graph `G_q` has minimum partite degree about `(1 - 1/(r+1) - η) n` or more,
while every `K_r`-packing leaves more than `η n²` edges uncovered.
-/

@[expose] public section

open SimpleGraph Finset

namespace BKLOTGen

/-- **Proposition 3.1, approximate threshold**. -/
theorem approxThreshold_lower {r : ℕ} (hr : 3 ≤ r) {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (h : ApproxThresholdLE r η δ) : 1 - 1 / ((r : ℝ) + 1) - η ≤ δ := by
  by_contra hlt
  push_neg at hlt
  set ε := (1 - 1 / ((r : ℝ) + 1) - η - δ) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hδε : δ + ε = 1 - 1 / ((r : ℝ) + 1) - η - ε := by rw [hε]; ring
  obtain ⟨n₀, hn₀⟩ := h ε hε0
  set m := n₀ + ⌈2 / ε⌉₊ + 3 with hm
  have hm3 : 3 ≤ m := by omega
  have hM3 : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hεm : 2 ≤ ε * m := by
    have := Nat.le_ceil (2 / ε)
    have : (⌈2 / ε⌉₊ : ℝ) ≤ m := by exact_mod_cast (by omega : ⌈2 / ε⌉₊ ≤ m)
    have h2 : 2 / ε ≤ m := by linarith
    rw [div_le_iff₀ hε0] at h2; linarith
  set L := ⌈4 / 3 * η * m⌉₊ + 1 with hL
  have hLlo : 4 / 3 * η * m < L := by
    have := Nat.le_ceil (4 / 3 * η * m); push_cast [hL]; linarith
  have hLhi : (L : ℝ) ≤ 4 / 3 * η * m + 2 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 / 3 * η * m by positivity)
    push_cast [hL]; linarith
  have hL2m : L ≤ 2 * m := by
    have : (L : ℝ) ≤ 2 * m := by nlinarith
    exact_mod_cast this
  set q := (2 * m - L) / (r + 1) with hq
  obtain ⟨f1, f2⟩ := q_facts r m L hL2m
  rw [← hq] at f1 f2
  have hqm : q ≤ m := by nlinarith
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 3 := ⟨r - 3, by omega⟩
  have e1 : s + 3 - 1 = s + 2 := by omega
  have e2 : s + 3 - 2 = s + 1 := by omega
  have hS : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hF1 : ((s : ℝ) + 4) * q + L ≤ 2 * m := by
    have : (s + 3 + 1) * q + L ≤ 2 * m := f1
    have h' : ((((s + 3 + 1) * q + L : ℕ)) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'; linarith
  have hF2 : (2 * m : ℝ) ≤ ((s : ℝ) + 4) * q + L + (s + 3) := by
    have h' : (((2 * m : ℕ)) : ℝ) ≤ (((s + 3 + 1) * q + L + (s + 3) : ℕ) : ℝ) := by
      exact_mod_cast f2
    push_cast at h'; linarith
  have hn : n₀ ≤ (s + 3 - 1) * m := by
    rw [e1]; nlinarith
  have hdense : IsDenseDivisible (xGraph (s + 3) m q) Prod.fst ((s + 3 - 1) * m) (δ + ε) := by
    refine xGraph_isDenseDivisible hqm ?_
    rw [e1, e2, hδε]
    push_cast
    have hpos : (0 : ℝ) < (s : ℝ) + 3 + 1 := by positivity
    have e : (1 : ℝ) - 1 / ((s : ℝ) + 3 + 1) - η - ε =
        ((s : ℝ) + 3 - (η + ε) * ((s : ℝ) + 3 + 1)) / ((s : ℝ) + 3 + 1) := by
      field_simp <;> ring
    rw [e, div_mul_eq_mul_div, div_le_iff₀ hpos]
    have hM0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hηm : 0 ≤ η * m := mul_nonneg hη.le hM0
    nlinarith [mul_le_mul_of_nonneg_left hεm
      (by positivity : (0 : ℝ) ≤ ((s : ℝ) + 4) * ((s : ℝ) + 2)), mul_nonneg hS hS,
      mul_nonneg hηm hS, mul_nonneg hηm (mul_nonneg hS hS)]
  obtain ⟨D, hDc, hDp, hDu⟩ := hn₀ _ _ _ _ hn hdense
  have hunc := xGraph_uncovered (by omega) hqm hDc hDp
  have hncast : (((s + 3 - 1) * m : ℕ) : ℝ) = ((s : ℝ) + 2) * m := by
    rw [e1]; push_cast; ring
  have hDu' : (#(uncovered (xGraph (s + 3) m q) D) : ℝ) ≤ η * (((s : ℝ) + 2) * m) ^ 2 := by
    rw [← hncast]; exact hDu
  clear hDu
  push_cast at hunc
  -- `2 m - (r + 1) q ≥ L > 4 η m / 3`
  have hgap : 4 / 3 * η * m < 2 * m - ((s : ℝ) + 3 + 1) * q := by linarith only [hF1, hLlo]
  have hM : (0 : ℝ) < m := by linarith only [hM3]
  have hcoef : (0 : ℝ) < ((s : ℝ) + 3) * ((s : ℝ) + 3 - 1) * ((s : ℝ) + 3 - 2) *
      (((s : ℝ) + 3 - 1) * m) / 4 := by
    have h1 : (0 : ℝ) < (s : ℝ) + 3 - 2 := by linarith only [hS]
    have h2 : (0 : ℝ) < (s : ℝ) + 3 - 1 := by linarith only [hS]
    have h3 : (0 : ℝ) < (s : ℝ) + 3 := by linarith only [hS]
    exact div_pos (mul_pos (mul_pos (mul_pos h3 h2) h1) (mul_pos h2 hM)) (by norm_num)
  have hlow := mul_lt_mul_of_pos_left hgap hcoef
  -- `r (r-1) (r-2) (r-1) m / 4 · 4 η m / 3 ≥ η ((r - 1) m)²`
  have hfin : η * (((s : ℝ) + 2) * m) ^ 2 ≤ ((s : ℝ) + 3) * ((s : ℝ) + 3 - 1) *
      ((s : ℝ) + 3 - 2) * (((s : ℝ) + 3 - 1) * m) / 4 * (4 / 3 * η * m) := by
    have : ((s : ℝ) + 3) * ((s : ℝ) + 3 - 1) * ((s : ℝ) + 3 - 2) * (((s : ℝ) + 3 - 1) * m) / 4 *
        (4 / 3 * η * m) = ((s : ℝ) + 3) * ((s : ℝ) + 1) / 3 * (η * (((s : ℝ) + 2) * m) ^ 2) := by
      ring
    rw [this]
    have h3 : (1 : ℝ) ≤ ((s : ℝ) + 3) * ((s : ℝ) + 1) / 3 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith only [mul_nonneg hS hS, hS]
    have h4 : 0 ≤ η * (((s : ℝ) + 2) * m) ^ 2 := by positivity
    calc η * (((s : ℝ) + 2) * m) ^ 2 = 1 * (η * (((s : ℝ) + 2) * m) ^ 2) := by ring
      _ ≤ ((s : ℝ) + 3) * ((s : ℝ) + 1) / 3 * (η * (((s : ℝ) + 2) * m) ^ 2) :=
        mul_le_mul_of_nonneg_right h3 h4
  linarith only [hDu', hunc, hlow, hfin]

end BKLOTGen
