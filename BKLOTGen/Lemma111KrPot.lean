/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Lemma111Pot

/-!
# The potential estimate of Lemma 11.1 for `K_r`

For the sweep of Corollary 9.4 for `K_r` (`r = t + 1`) we need `a b e^{q D} < 2^{s+1}` with
`a, b ≤ r n`, `q ≤ 2^{t+6} r² ρ`, `D ≤ 2 r ρ n` and `s + 1 ≥ ρ n / (64 r k)`, which holds for large
`n` when `ρ ≤ 1/(2^{t+16} r⁴ k)`.
-/

@[expose] public section

namespace BKLOTGen

/-- **The potential estimate for `K_r`.** -/
theorem pot_estimateK {ρ : ℝ} {k t : ℕ} (hk : 1 ≤ k) (hρ0 : 0 < ρ)
    (hρ : ρ ≤ 1 / (2 ^ (t + 16) * ((t : ℝ) + 1) ^ 4 * k)) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (a b q : ℝ) (D s : ℕ), 0 ≤ a → a ≤ ((t : ℝ) + 1) * n →
      0 ≤ b → b ≤ ((t : ℝ) + 1) * n → 0 ≤ q → q ≤ 2 ^ (t + 6) * ((t : ℝ) + 1) ^ 2 * ρ →
      (D : ℝ) ≤ 2 * ((t : ℝ) + 1) * ρ * n → ρ * n / (64 * ((t : ℝ) + 1) * k) ≤ s + 1 →
      a * b * Real.exp (q * D) < 2 ^ (s + 1) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hT1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by have : (0 : ℝ) ≤ t := Nat.cast_nonneg _; linarith
  set T : ℝ := (t : ℝ) + 1 with hT
  set c : ℝ := ρ / (256 * T * k) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨⌈6 * T ^ 2 / c ^ 3⌉₊ + 1, fun n hn a b q D s ha0 ha hb0 hb hq0 hq hD hs => ?_⟩
  have hnR : 6 * T ^ 2 / c ^ 3 < (n : ℝ) := by
    have := Nat.le_ceil (6 * T ^ 2 / c ^ 3)
    have h2 : ((⌈6 * T ^ 2 / c ^ 3⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    linarith
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hnR
  -- `q D ≤ c n`
  have h1 : q * D ≤ c * n := by
    have hρ' : ρ * (2 ^ (t + 16) * T ^ 4 * k) ≤ 1 := by
      rwa [le_div_iff₀ (by positivity)] at hρ
    have hpow : (2 : ℝ) ^ (t + 16) = 2 ^ (t + 6) * 2 ^ 10 := by rw [← pow_add]
    have h2 : q * D ≤ 2 ^ (t + 6) * T ^ 2 * ρ * (2 * T * ρ * n) :=
      mul_le_mul hq hD (Nat.cast_nonneg _) (by positivity)
    have h3 : 2 ^ (t + 6) * T ^ 2 * ρ * (2 * T * ρ * n) ≤ c * n := by
      rw [hc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have e : 2 ^ (t + 6) * T ^ 2 * ρ * (2 * T * ρ * n) * (256 * T * k) =
          (ρ * (2 ^ (t + 6) * 2 ^ 10 * T ^ 4 * k)) * (ρ * n / 2) := by ring
      rw [e, ← hpow]
      have : 0 ≤ ρ * n / 2 := by positivity
      have h4 := mul_le_mul_of_nonneg_right hρ' this
      linarith
    linarith
  -- `2^{s+1} ≥ e^{2 c n}`
  have h2 : Real.exp (2 * c * n) ≤ 2 ^ (s + 1) := by
    refine le_trans (Real.exp_le_exp.2 ?_) (BKLOT.exp_half_le_two_pow (s + 1))
    push_cast
    have : 2 * c * n = ρ * n / (64 * T * k) / 2 := by rw [hc]; field_simp; ring
    rw [this]
    linarith
  -- `a b ≤ T² n² < e^{c n}`
  have h3 : a * b < Real.exp (c * n) := by
    have hab : a * b ≤ T ^ 2 * (n : ℝ) ^ 2 := by
      have := mul_le_mul ha hb hb0 (by positivity)
      nlinarith
    have hexp : (c * n) ^ 3 / 6 ≤ Real.exp (c * n) := by
      have := Real.pow_div_factorial_le_exp (c * n) (by positivity) 3
      simpa [Nat.factorial] using this
    have h4 : T ^ 2 * (n : ℝ) ^ 2 < (c * n) ^ 3 / 6 := by
      have h5 : 6 * T ^ 2 < c ^ 3 * n := by
        rw [div_lt_iff₀ (by positivity)] at hnR; linarith
      have : (c * n) ^ 3 / 6 = c ^ 3 * n * n ^ 2 / 6 := by ring
      rw [this]
      have h6 : 0 < (n : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  calc a * b * Real.exp (q * D) ≤ a * b * Real.exp (c * n) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) (by positivity)
    _ < Real.exp (c * n) * Real.exp (c * n) :=
        mul_lt_mul_of_pos_right h3 (Real.exp_pos _)
    _ = Real.exp (2 * c * n) := by rw [← Real.exp_add]; ring_nf
    _ ≤ 2 ^ (s + 1) := h2

end BKLOTGen
