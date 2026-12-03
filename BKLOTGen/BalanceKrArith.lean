/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The arithmetic of Lemma 10.1 for `K_r` with explicit asymptotics

`T ≥ 1` dominates all constants depending on `k`, `r` and the Dickson bound; `γ' ≤ 1/4`;
`q` with `2^20 T^8 ≤ γ' q` is the grid size of the rook graph; the parameters of the balancing
graph are `a n`, `b n`, `c n`, `d n` with
`a = γ'/(2^20 T^8 q^4)`, `b = γ'/(2^10 T^3)`, `c = 1/(16 T q^2)`, `d = a γ'/(2^10 T^8)`,
and `y = n/k ≥ 2^40 T^12 (q+1)^4/γ'`. The lemmas below are the real inequalities behind the
room conditions of `BKLOTGen.Bal.exists_balancingK`.
-/

@[expose] public section

namespace BKLOTGen.Bal

/-- The constants of the asymptotic Lemma 10.1 for `K_r`. -/
structure BalK (T kR RR γ' ε q a b c d y : ℝ) : Prop where
  hT1 : 1 ≤ T
  hk1 : 1 ≤ kR
  hkT : kR ≤ T
  hR3 : 3 ≤ RR
  hRT : RR ≤ T
  hγ : 0 < γ'
  hγε : γ' ≤ ε
  hε4 : ε ≤ 1 / 4
  hkε : 8 * RR ≤ kR * ε
  hq1 : 1 ≤ q
  hq : 2 ^ 20 * T ^ 8 ≤ γ' * q
  ha : a = γ' / (2 ^ 20 * T ^ 8 * q ^ 4)
  hb : b = γ' / (2 ^ 10 * T ^ 3)
  hc : c = 1 / (16 * T * q ^ 2)
  hd : d = a * γ' / (2 ^ 10 * T ^ 8)
  hy : 2 ^ 40 * T ^ 12 * (q + 1) ^ 4 / γ' ≤ y

namespace BalK

variable {T kR RR γ' ε q a b c d y : ℝ} (h : BalK T kR RR γ' ε q a b c d y)
include h

theorem T0 : 0 < T := by linarith [h.hT1]
theorem k0 : 0 < kR := by linarith [h.hk1]
theorem q0 : 0 < q := by linarith [h.hq1]
theorem ε0 : 0 < ε := lt_of_lt_of_le h.hγ h.hγε
theorem γ4 : γ' ≤ 1 / 4 := h.hγε.trans h.hε4
theorem a0 : 0 < a := by rw [h.ha]; have := h.T0; have := h.q0; have := h.hγ; positivity
theorem b0 : 0 < b := by rw [h.hb]; have := h.T0; have := h.hγ; positivity
theorem c0 : 0 < c := by rw [h.hc]; have := h.T0; have := h.q0; positivity
theorem d0 : 0 < d := by
  rw [h.hd]; have := h.T0; have := h.hγ; have := h.a0; positivity

theorem Tpow {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) : T ^ m₁ ≤ T ^ m₂ := pow_le_pow_right₀ h.hT1 hm
theorem qpow {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) : q ^ m₁ ≤ q ^ m₂ := pow_le_pow_right₀ h.hq1 hm

/-- `T⁵ a q² ≤ γ'/2^20`. -/
theorem Taq : T ^ 5 * a * q ^ 2 ≤ γ' / 2 ^ 20 := by
  have hT := h.T0; have hq := h.q0; have hγ := h.hγ
  have h1 : T ^ 5 * q ^ 2 ≤ T ^ 8 * q ^ 4 :=
    mul_le_mul (h.Tpow (by norm_num)) (h.qpow (by norm_num)) (by positivity) (by positivity)
  rw [h.ha, show T ^ 5 * (γ' / (2 ^ 20 * T ^ 8 * q ^ 4)) * q ^ 2 =
    γ' * (T ^ 5 * q ^ 2) / (2 ^ 20 * T ^ 8 * q ^ 4) by ring,
    div_le_div_iff₀ (by positivity) (by norm_num)]
  have h2 : γ' * (T ^ 5 * q ^ 2) ≤ γ' * (T ^ 8 * q ^ 4) := mul_le_mul_of_nonneg_left h1 hγ.le
  nlinarith

theorem Ta : T ^ 5 * a ≤ γ' / 2 ^ 20 := by
  have h1 := h.Taq
  have h2 : T ^ 5 * a ≤ T ^ 5 * a * q ^ 2 :=
    le_mul_of_one_le_right (by have := h.a0; have := h.T0; positivity) (one_le_pow₀ h.hq1)
  linarith

/-- `T⁷ d ≤ a/2^12`. -/
theorem Td : T ^ 7 * d ≤ a / 2 ^ 12 := by
  have hT := h.T0; have ha := h.a0; have hγ := h.hγ
  rw [h.hd, show T ^ 7 * (a * γ' / (2 ^ 10 * T ^ 8)) = a * γ' / (2 ^ 10 * T) by
    field_simp, div_le_div_iff₀ (by positivity) (by norm_num)]
  have h1 : γ' ≤ 1 / 4 * T := by have := h.γ4; nlinarith [h.hT1]
  nlinarith

theorem d_le_a : d ≤ a := by
  have h1 := h.Td
  have h2 : d ≤ T ^ 7 * d := le_mul_of_one_le_left h.d0.le (one_le_pow₀ h.hT1)
  have := h.a0
  linarith

/-- `T³ b ≤ γ'/2^10`. -/
theorem Tb : T ^ 3 * b = γ' / 2 ^ 10 := by
  have hT := h.T0
  rw [h.hb]; field_simp

/-- `T^8 ≤ γ' q / 2^20`. -/
theorem Tq : T ^ 8 / (γ' * q) ≤ 1 / 2 ^ 20 := by
  have hγq : 0 < γ' * q := by have := h.hγ; have := h.q0; positivity
  rw [div_le_div_iff₀ hγq (by norm_num)]
  linarith [h.hq]

theorem y0 : 0 < y := by
  have := h.hy; have hT := h.T0; have hq := h.q0; have hγ := h.hγ
  have : 0 < 2 ^ 40 * T ^ 12 * (q + 1) ^ 4 / γ' := by positivity
  linarith

/-- The size condition, for constants up to `2^40 T^12 (q+1)^4`. -/
theorem big {C : ℝ} (hC : C ≤ 2 ^ 40 * T ^ 12 * (q + 1) ^ 4) : C ≤ y := by
  have hT := h.T0; have hq := h.q0; have hγ := h.hγ
  have h1 : 2 ^ 40 * T ^ 12 * (q + 1) ^ 4 ≤ 2 ^ 40 * T ^ 12 * (q + 1) ^ 4 / γ' := by
    rw [le_div_iff₀ hγ]
    have : (0 : ℝ) ≤ 2 ^ 40 * T ^ 12 * (q + 1) ^ 4 := by positivity
    nlinarith [h.γ4]
  linarith [h.hy]

theorem Tqbig : T ^ 4 * (q + 1) ^ 4 ≤ 2 ^ 40 * T ^ 12 * (q + 1) ^ 4 := by
  have hT := h.T0; have hq := h.q0
  have h1 : T ^ 4 ≤ T ^ 12 := h.Tpow (by norm_num)
  have h2 : (0 : ℝ) ≤ (q + 1) ^ 4 := by positivity
  have h3 := mul_le_mul_of_nonneg_right h1 h2
  have h4 : (0 : ℝ) ≤ T ^ 12 * (q + 1) ^ 4 := by positivity
  nlinarith

/-- The terms `T^m (a n)` with `n = k y`, `m ≤ 4`. -/
theorem an_small {n : ℝ} (hn : n = kR * y) : T ^ 4 * (a * n) ≤ γ' * y / 2 ^ 20 := by
  have hT := h.T0; have ha := h.a0; have hy := h.y0
  have h1 : T ^ 4 * (a * n) ≤ T ^ 5 * a * y := by
    rw [hn]
    have : T ^ 4 * (a * (kR * y)) = T ^ 4 * kR * (a * y) := by ring
    rw [this, show T ^ 5 * a * y = T ^ 4 * T * (a * y) by ring]
    have h2 : T ^ 4 * kR ≤ T ^ 4 * T := mul_le_mul_of_nonneg_left h.hkT (by positivity)
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have h2 : T ^ 5 * a * y ≤ γ' / 2 ^ 20 * y := mul_le_mul_of_nonneg_right h.Ta hy.le
  linarith

/-- The terms `T^m b`, `m ≤ 3`. -/
theorem Tb_le {m : ℕ} (hm : m ≤ 3) : T ^ m * b ≤ γ' / 2 ^ 10 := by
  rw [← h.Tb]
  exact mul_le_mul_of_nonneg_right (h.Tpow hm) h.b0.le

theorem bn_small {n : ℝ} (hn : n = kR * y) : T * (b * n) ≤ γ' * y / 2 ^ 10 := by
  have hT := h.T0; have hb := h.b0; have hy := h.y0
  rw [hn]
  have h1 : T * (b * (kR * y)) ≤ T ^ 2 * b * y := by
    have : T * (b * (kR * y)) = T * kR * (b * y) := by ring
    rw [this, show T ^ 2 * b * y = T * T * (b * y) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.hkT hT.le) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right (h.Tb_le (m := 2) (by norm_num)) hy.le
  linarith

theorem bn_deg {n : ℝ} (hn0 : 0 ≤ n) : T * (b * n) ≤ γ' * n / 2 ^ 10 := by
  have h1 := mul_le_mul_of_nonneg_right (h.Tb_le (m := 1) (by norm_num)) hn0
  rw [pow_one] at h1
  linarith

/-- The rook-graph quotient: `T⁴ Y / q ≤ γ' Y / 2^20`. -/
theorem rq' {Y : ℝ} (hY : 0 ≤ Y) : T ^ 4 * Y / q ≤ γ' * Y / 2 ^ 20 := by
  have hT := h.T0; have hq := h.q0; have hγ := h.hγ
  rw [div_le_div_iff₀ hq (by norm_num)]
  have h1 : 2 ^ 20 * T ^ 8 * Y ≤ γ' * q * Y := mul_le_mul_of_nonneg_right h.hq hY
  have h2 : T ^ 4 ≤ T ^ 8 := h.Tpow (by norm_num)
  have h3 : T ^ 4 * Y ≤ T ^ 8 * Y := mul_le_mul_of_nonneg_right h2 hY
  nlinarith

/-- The size condition. -/
theorem bigγ {C : ℝ} (hC : C ≤ 2 ^ 40 * T ^ 12 * (q + 1) ^ 4) : C ≤ γ' * y := by
  have hγ := h.hγ
  have h1 := h.hy
  rw [div_le_iff₀ hγ] at h1
  linarith

end BalK

end BKLOTGen.Bal
