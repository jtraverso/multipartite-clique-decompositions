/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.Thm11Kr
public import BKLOTGen.Main

/-!
# Theorem 1.1, Corollary 1.6 and the Latin-square corollaries for every `r ≥ 3`

Restatements with `r` in place of `t + 1`, and the consequences for mutually orthogonal Latin
squares: Corollary 3.2 and Theorem 1.4 hold for `r = k + 2 ≥ 3` as soon as
`δ̂^η_{K_r} ≤ δ` for every `η > 0` (with `1 - 1/(16 r) ≤ δ`, which holds for the threshold
`1 - 1/(10⁶ r³)` of Theorem 1.2 (ii)).
-/

@[expose] public section

open Finset

namespace BKLOTGen

/-- **Theorem 1.1 for `K_r`**, `r ≥ 3`, under `1 - 1/(16 r) ≤ δ`. -/
theorem theorem_1_1' {r : ℕ} (hr : 3 ≤ r) {δ : ℝ} (hδ : 1 - 1 / (16 * (r : ℝ)) ≤ δ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ (ApproxThresholdLE r η δ →
      ∃ n₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
        [DecidableRel G.Adj] (part : W → Fin r) (n : ℕ), n₀ ≤ n →
        IsDenseDivisible G part n (δ + ε) → ∃ D, IsCliqueDecomp r G D) := by
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  have hδ' : 1 - 1 / (16 * ((t : ℝ) + 1)) ≤ δ := by push_cast at hδ; exact hδ
  exact theorem11Kr (t := t) (by omega) hδ' hε

theorem one_sub_le_of_le {r : ℝ} (hr : 2 ≤ r) :
    1 - 1 / (16 * r) ≤ 1 - 1 / (10 ^ 6 * r ^ 3) := by
  have h1 : 1 / (10 ^ 6 * r ^ 3) ≤ 1 / (16 * r) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 : ℝ) ≤ r ^ 2 := by nlinarith
    nlinarith
  linarith

/-- **Corollary 3.2 for `r = k + 2 ≥ 3` from approximate decompositions.** -/
theorem corollary_3_2_of_approx' {k : ℕ} (hk : 1 ≤ k) {δ : ℝ}
    (hδ : 1 - 1 / (16 * ((k : ℝ) + 2)) ≤ δ)
    (h : ∀ η : ℝ, 0 < η → ApproxThresholdLE (k + 2) η δ) :
    MOLSCompletable k ((1 - δ) / 4) :=
  corollary_3_2' hk (cor16_of_approxKr (by omega) (by push_cast; exact hδ) h)

/-- **Theorem 1.4 for `r = k + 2 ≥ 3` from approximate decompositions** at the threshold
`1 - 1/(10⁶ r³)` of Theorem 1.2 (ii). -/
theorem theorem_1_4_of_approx' {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ η : ℝ, 0 < η → ApproxThresholdLE (k + 2) η (1 - 1 / (10 ^ 6 * ((k : ℝ) + 2) ^ 3))) :
    MOLSCompletable k (9 / (10 ^ 7 * ((k : ℝ) + 2) ^ 3)) := by
  refine theorem_1_4_of_cor16' (cor16_of_approxKr (by omega) ?_ h)
  push_cast
  exact one_sub_le_of_le (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)

end BKLOTGen
