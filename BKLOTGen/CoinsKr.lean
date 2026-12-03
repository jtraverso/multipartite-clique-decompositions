/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PseudorandomLib.Bernstein

/-!
# Independent coins and sums of products over disjoint supports

Towards the reserve of Lemma 8.1 of BKLOT for `K_r` (route (b) of `PLAN_THEOREM_1_1.md`, W6):
on a finite index type `ι`, the product space `coin ρ` of independent coins of bias `ρ`
(`Pseudorandom.IsPMF`, from the registered EGJ entry). For a family of supports `T p ⊆ ι`
(`p ∈ S`), `sumInd S T ω` counts the `p` such that all coins of `T p` show heads. Its expectation
is `∑ p, ρ ^ |T p|` (`pE_sumInd`), and if the supports are pairwise disjoint, changing one coin
changes it by at most `1` (`coordGap_sumInd`), so the Bernstein bounds of EGJ
(`Pseudorandom.pE_lower_tail`, `Pseudorandom.pE_upper_tail`) give
`P(|sumInd - E sumInd| ≥ t) ≤ exp(-t² / (2 (|⋃ T p| + t)))` (`lower_tail_sumInd`,
`upper_tail_sumInd`).
-/

@[expose] public section

open Finset Pseudorandom

namespace BKLOTGen.Coins

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Independent coins of bias `ρ`. -/
noncomputable def coin (ρ : ℝ) : ι → Bool → ℝ := fun _ b => if b then ρ else 1 - ρ

omit [Fintype ι] [DecidableEq ι] in
theorem coin_pmf {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : IsPMF (coin (ι := ι) ρ) := by
  refine ⟨fun _ b => ?_, fun _ => ?_⟩
  · cases b <;> simp [coin] <;> linarith
  · simp [coin]

/-- All coins of `T` show heads, as a real indicator. -/
noncomputable def ind (T : Finset ι) (ω : ι → Bool) : ℝ := ∏ i ∈ T, if ω i then 1 else 0

theorem ind_eq (T : Finset ι) (ω : ι → Bool) :
    ind T ω = if ∀ i ∈ T, ω i = true then 1 else 0 := by
  unfold ind
  split_ifs with h
  · exact prod_eq_one fun i hi => by simp [h i hi]
  · push_neg at h
    obtain ⟨i, hi, hf⟩ := h
    exact prod_eq_zero hi (by simp [hf])

theorem ind_nonneg (T : Finset ι) (ω : ι → Bool) : 0 ≤ ind T ω := by
  rw [ind_eq]; split_ifs <;> norm_num

theorem ind_le_one (T : Finset ι) (ω : ι → Bool) : ind T ω ≤ 1 := by
  rw [ind_eq]; split_ifs <;> norm_num

theorem ind_update_of_notMem {T : Finset ι} {i : ι} (hi : i ∉ T) (ω : ι → Bool) (a : Bool) :
    ind T (Function.update ω i a) = ind T ω :=
  prod_congr rfl fun j hj => by rw [Function.update_of_ne (fun h : j = i => hi (h ▸ hj))]

theorem pE_ind {ρ : ℝ} (T : Finset ι) : pE (coin ρ) (ind T) = ρ ^ #T := by
  have h := pE_prod (P := coin (ι := ι) ρ)
    (fun i b => if i ∈ T then (if b then (1 : ℝ) else 0) else 1)
  have hl : (fun ω : ι → Bool => ∏ i, (if i ∈ T then (if ω i then (1 : ℝ) else 0) else 1)) =
      ind T := by
    funext ω
    rw [prod_ite_mem, univ_inter]
    rfl
  have hr : ∀ i, ∑ b, coin ρ i b * (if i ∈ T then (if b then (1 : ℝ) else 0) else 1) =
      if i ∈ T then ρ else 1 := by
    intro i
    by_cases hi : i ∈ T <;> simp [hi, coin]
  rw [hl] at h
  rw [h]
  simp only [hr]
  rw [prod_ite_mem, univ_inter, prod_const]

/-- The number of `p ∈ S` all of whose coins show heads. -/
noncomputable def sumInd {κ : Type*} (S : Finset κ) (T : κ → Finset ι) (ω : ι → Bool) : ℝ :=
  ∑ p ∈ S, ind (T p) ω

theorem pE_sumInd {ρ : ℝ} {κ : Type*} (S : Finset κ) (T : κ → Finset ι) :
    pE (coin ρ) (sumInd S T) = ∑ p ∈ S, ρ ^ #(T p) := by
  unfold sumInd
  rw [pE_sum]
  exact sum_congr rfl fun p _ => pE_ind (T p)

/-- **Bounded differences** for disjoint supports: only the coins of `⋃ T p` matter, each by at
most `1`. -/
theorem coordGap_sumInd {κ : Type*} {S : Finset κ} {T : κ → Finset ι}
    (hdisj : ∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → Disjoint (T p) (T p')) :
    CoordGap (sumInd S T) (fun i => if i ∈ S.biUnion T then (1 : ℝ) else 0) := by
  classical
  intro i ω a b
  dsimp only
  unfold sumInd
  by_cases hiU : i ∈ S.biUnion T
  · rw [if_pos hiU]
    rw [← sum_sub_distrib, ← sum_filter_add_sum_filter_not S (fun p => i ∈ T p)]
    rw [sum_eq_zero (s := S.filter fun p => i ∉ T p) (fun p hp => by
      rw [ind_update_of_notMem (mem_filter.1 hp).2, ind_update_of_notMem (mem_filter.1 hp).2,
        sub_self]), add_zero]
    have hcard : #(S.filter fun p => i ∈ T p) ≤ 1 := by
      refine card_le_one.2 fun p hp p' hp' => ?_
      by_contra h
      exact disjoint_left.1 (hdisj p (mem_filter.1 hp).1 p' (mem_filter.1 hp').1 h)
        (mem_filter.1 hp).2 (mem_filter.1 hp').2
    calc |∑ p ∈ S.filter (fun p => i ∈ T p),
          (ind (T p) (Function.update ω i a) - ind (T p) (Function.update ω i b))|
        ≤ ∑ p ∈ S.filter (fun p => i ∈ T p),
          |ind (T p) (Function.update ω i a) - ind (T p) (Function.update ω i b)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ S.filter (fun p => i ∈ T p), (1 : ℝ) := by
          refine sum_le_sum fun p _ => abs_sub_le_iff.2 ⟨?_, ?_⟩
          · linarith [ind_le_one (T p) (Function.update ω i a),
              ind_nonneg (T p) (Function.update ω i b)]
          · linarith [ind_le_one (T p) (Function.update ω i b),
              ind_nonneg (T p) (Function.update ω i a)]
      _ = #(S.filter fun p => i ∈ T p) := by rw [sum_const, nsmul_one]
      _ ≤ 1 := by exact_mod_cast hcard
  · rw [if_neg hiU, ← sum_sub_distrib, sum_eq_zero, abs_zero]
    intro p hp
    have : i ∉ T p := fun h => hiU (mem_biUnion.2 ⟨p, hp, h⟩)
    rw [ind_update_of_notMem this, ind_update_of_notMem this, sub_self]

omit [Fintype ι] in
theorem coordRare_univ (f : (ι → Bool) → ℝ) : CoordRare f (fun _ => univ) :=
  fun _ _ a _ ha => absurd (mem_univ a) ha

theorem coord_bounds (U : Finset ι) (i : ι) :
    0 ≤ (if i ∈ U then (1 : ℝ) else 0) ∧ (if i ∈ U then (1 : ℝ) else 0) ≤ 1 := by
  constructor <;> split_ifs <;> norm_num

theorem sum_var (U : Finset ι) :
    (∑ i, (1 : ℝ) * (if i ∈ U then (1 : ℝ) else 0) ^ 2) = #U := by
  rw [← sum_subset (subset_univ U) (fun i _ hi => by simp [hi])]
  rw [sum_congr rfl (fun i hi => by simp [hi] :
    ∀ i ∈ U, (1 : ℝ) * (if i ∈ U then (1 : ℝ) else 0) ^ 2 = 1)]
  simp

/-- **Lower tail** for sums of products over disjoint supports. -/
theorem lower_tail_sumInd {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {κ : Type*} {S : Finset κ}
    {T : κ → Finset ι} (hdisj : ∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → Disjoint (T p) (T p'))
    {t : ℝ} (ht : 0 < t) :
    pProb (coin ρ) (fun ω => t ≤ pE (coin ρ) (sumInd S T) - sumInd S T ω) ≤
      Real.exp (-(t ^ 2 / (2 * (#(S.biUnion T) + t)))) := by
  have h := pE_lower_tail (coin ρ) (coin_pmf h0 h1) (sumInd S T)
    (fun i => if i ∈ S.biUnion T then 1 else 0) (fun _ => 1) (fun _ => univ) 1 one_pos
    (coord_bounds _) (coordGap_sumInd hdisj) (coordRare_univ _)
    (fun i => le_of_eq ((coin_pmf h0 h1).2 i)) t ht
  rw [sum_var, one_mul] at h
  exact h

/-- **Upper tail** for sums of products over disjoint supports. -/
theorem upper_tail_sumInd {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {κ : Type*} {S : Finset κ}
    {T : κ → Finset ι} (hdisj : ∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → Disjoint (T p) (T p'))
    {t : ℝ} (ht : 0 < t) :
    pProb (coin ρ) (fun ω => t ≤ sumInd S T ω - pE (coin ρ) (sumInd S T)) ≤
      Real.exp (-(t ^ 2 / (2 * (#(S.biUnion T) + t)))) := by
  have h := pE_upper_tail (coin ρ) (coin_pmf h0 h1) (sumInd S T)
    (fun i => if i ∈ S.biUnion T then 1 else 0) (fun _ => 1) (fun _ => univ) 1 one_pos
    (coord_bounds _) (coordGap_sumInd hdisj) (coordRare_univ _)
    (fun i => le_of_eq ((coin_pmf h0 h1).2 i)) t ht
  rw [sum_var, one_mul] at h
  exact h

/-- The Bernstein exponent is monotone in the variance proxy. -/
theorem exp_tail_mono_K {K₁ K₂ t : ℝ} (hK₁ : 0 ≤ K₁) (ht : 0 ≤ t) (hK : K₁ ≤ K₂) :
    Real.exp (-(t ^ 2 / (2 * (K₁ + t)))) ≤ Real.exp (-(t ^ 2 / (2 * (K₂ + t)))) := by
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  rcases (add_nonneg hK₁ ht).lt_or_eq with hpos | hzero
  · exact div_le_div_of_nonneg_left (sq_nonneg t) (by linarith) (by linarith)
  · have ht0 : t = 0 := by linarith
    subst ht0
    simp

/-- The Bernstein exponent is monotone in the deviation. -/
theorem exp_tail_mono {K t₁ t₂ : ℝ} (hK : 0 ≤ K) (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    Real.exp (-(t₂ ^ 2 / (2 * (K + t₂)))) ≤ Real.exp (-(t₁ ^ 2 / (2 * (K + t₁)))) := by
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  rcases (add_nonneg hK ht₁).lt_or_eq with hpos | hzero
  · have hpos2 : 0 < K + t₂ := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : t₁ ^ 2 * (K + t₂) ≤ t₂ ^ 2 * (K + t₁) := by
      have h1 : 0 ≤ t₂ - t₁ := by linarith
      have h2 : 0 ≤ K * (t₂ ^ 2 - t₁ ^ 2) := mul_nonneg hK (by nlinarith)
      have h3 : 0 ≤ t₁ * t₂ * (t₂ - t₁) := mul_nonneg (mul_nonneg ht₁ (by linarith)) h1
      nlinarith
    nlinarith
  · have hK0 : K = 0 := by linarith
    have ht0 : t₁ = 0 := by linarith
    subst hK0 ht0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, mul_zero,
      div_zero]
    positivity

end BKLOTGen.Coins
