/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.ReserveKr

/-!
# Degree concentration of the random reserve

For a vertex `v` and a set `S`, the number of reserve neighbours of `v` in `S` is a sum of
independent coins over the edges `v u` (`u ∈ N_E(v, S)`), so it is `ρ d_E(v, S) ± t` except with
probability `2 exp(-t² / (2 (|V| + t)))` (`pProb_deg_dev_le`). Together with the robustness of
`ReserveKr` this gives a reserve which is robust and has concentrated degrees into every set of a
prescribed finite family of test pairs `(v, S)` (`exists_robust_reserve_deg`), as needed for the
divisibility bookkeeping of Lemma 8.1 of BKLOT (`d_R(v, V_j) = ρ d_G(v, V_j) ± α n`).
-/

@[expose] public section

open Finset Pseudorandom BKLOTGen.Coins

namespace BKLOTGen.ResKr

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `F`-neighbours of `v` in `S`. -/
def nbF (F : Finset (Sym2 V)) (v : V) (S : Finset V) : Finset V := S.filter fun u => s(v, u) ∈ F

/-- The coin of the edge `v u`. -/
def dsupp (E : Finset (Sym2 V)) (v u : V) : Finset E := ({s(v, u)} : Finset (Sym2 V)).subtype (· ∈ E)

theorem mem_dsupp {E : Finset (Sym2 V)} {v u : V} {i : E} : i ∈ dsupp E v u ↔ i.1 = s(v, u) := by
  simp [dsupp, mem_subtype]

theorem card_dsupp_le (E : Finset (Sym2 V)) (v u : V) : #(dsupp E v u) ≤ 1 := by
  rw [dsupp, card_subtype]
  exact (card_filter_le _ _).trans (card_singleton _).le

theorem card_dsupp {E : Finset (Sym2 V)} {v u : V} (h : s(v, u) ∈ E) : #(dsupp E v u) = 1 := by
  rw [dsupp, card_subtype, filter_true_of_mem (fun e he => by rw [mem_singleton.1 he]; exact h),
    card_singleton]

theorem nbF_rset_eq (E : Finset (Sym2 V)) (v : V) (S : Finset V) (ω : E → Bool) :
    (#(nbF (rset E ω) v S) : ℝ) = sumInd (nbF E v S) (dsupp E v) ω := by
  unfold sumInd
  have h : ∀ u ∈ nbF E v S, ind (dsupp E v u) ω = if s(v, u) ∈ rset E ω then 1 else 0 := by
    intro u hu
    have hE : s(v, u) ∈ E := (mem_filter.1 hu).2
    rw [ind_eq]
    refine if_congr ⟨fun h' => mem_rset.2 ⟨hE, h' ⟨_, hE⟩ (mem_dsupp.2 rfl)⟩, fun h' i hi => ?_⟩
      rfl rfl
    obtain ⟨hE', hω⟩ := mem_rset.1 h'
    have : i = ⟨s(v, u), hE'⟩ := Subtype.ext (mem_dsupp.1 hi)
    rw [this]
    exact hω
  rw [sum_congr rfl h, sum_boole, nbF, nbF, filter_filter]
  congr 2
  ext u
  simp only [mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, rset_subset E ω h2, h2⟩
  · rintro ⟨h1, -, h2⟩
    exact ⟨h1, h2⟩

theorem pE_nbF {ρ : ℝ} (E : Finset (Sym2 V)) (v : V) (S : Finset V) :
    pE (coin ρ) (sumInd (nbF E v S) (dsupp E v)) = ρ * #(nbF E v S) := by
  rw [pE_sumInd]
  have : ∀ u ∈ nbF E v S, ρ ^ #(dsupp E v u) = ρ := by
    intro u hu
    rw [card_dsupp (mem_filter.1 hu).2, pow_one]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_comm]

theorem dsupp_disjoint (E : Finset (Sym2 V)) (v : V) (S : Finset V) :
    ∀ u ∈ nbF E v S, ∀ u' ∈ nbF E v S, u ≠ u' → Disjoint (dsupp E v u) (dsupp E v u') := by
  intro u _ u' _ hne
  refine disjoint_left.2 fun i hi hi' => hne ?_
  exact Sym2.congr_right.1 ((mem_dsupp.1 hi).symm.trans (mem_dsupp.1 hi'))

theorem card_biUnion_dsupp_le (E : Finset (Sym2 V)) (v : V) (S : Finset V) :
    #((nbF E v S).biUnion (dsupp E v)) ≤ Fintype.card V := by
  calc _ ≤ ∑ u ∈ nbF E v S, #(dsupp E v u) := card_biUnion_le
    _ ≤ ∑ _u ∈ nbF E v S, 1 := sum_le_sum fun u _ => card_dsupp_le E v u
    _ = #(nbF E v S) := by simp
    _ ≤ Fintype.card V := card_le_univ _

/-- **Degree concentration.** -/
theorem pProb_deg_dev_le (E : Finset (Sym2 V)) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (v : V)
    (S : Finset V) {t : ℝ} (ht : 0 < t) :
    pProb (coin ρ) (fun ω : E → Bool => t ≤ |(#(nbF (rset E ω) v S) : ℝ) - ρ * #(nbF E v S)|) ≤
      2 * Real.exp (-(t ^ 2 / (2 * (Fintype.card V + t)))) := by
  have hP := coin_pmf (ι := E) h0 h1
  set X := sumInd (nbF E v S) (dsupp E v)
  have hK : (#((nbF E v S).biUnion (dsupp E v)) : ℝ) ≤ Fintype.card V := by
    exact_mod_cast card_biUnion_dsupp_le E v S
  have hlo := (lower_tail_sumInd h0 h1 (dsupp_disjoint E v S) ht).trans
    (exp_tail_mono_K (Nat.cast_nonneg _) ht.le hK)
  have hup := (upper_tail_sumInd h0 h1 (dsupp_disjoint E v S) ht).trans
    (exp_tail_mono_K (Nat.cast_nonneg _) ht.le hK)
  rw [pE_nbF] at hlo hup
  calc _ ≤ pProb (coin ρ) (fun ω => t ≤ ρ * #(nbF E v S) - X ω ∨
        t ≤ X ω - ρ * #(nbF E v S)) := by
        refine pProb_mono hP fun ω h => ?_
        rw [nbF_rset_eq] at h
        rcases le_abs'.1 h with h' | h'
        · left; linarith
        · right; linarith
    _ ≤ _ := (pProb_or_le hP _ _).trans (by linarith)

/-- **A robust reserve with concentrated degrees.** -/
theorem exists_robust_reserve_deg (E : Finset (Sym2 V)) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1)
    {J d : ℕ} (hd : 1 ≤ d) (𝒮 : Finset (V × Finset V)) {t : ℝ} (ht : 0 < t)
    (hcount : (J * (Fintype.card V + 1) ^ (J * Fintype.card V + 1) * 2 ^ Fintype.card V : ℝ) *
      theta E ρ J d + 2 * #𝒮 * Real.exp (-(t ^ 2 / (2 * (Fintype.card V + t)))) < 1) :
    ∃ R ⊆ E, Robust E R ρ J d ∧
      ∀ p ∈ 𝒮, |(#(nbF R p.1 p.2) : ℝ) - ρ * #(nbF E p.1 p.2)| < t := by
  have hP := coin_pmf (ι := E) h0.le h1
  have hdeg : pProb (coin ρ) (fun ω : E → Bool => ∃ p ∈ 𝒮,
      t ≤ |(#(nbF (rset E ω) p.1 p.2) : ℝ) - ρ * #(nbF E p.1 p.2)|) ≤
      2 * #𝒮 * Real.exp (-(t ^ 2 / (2 * (Fintype.card V + t)))) := by
    refine (pProb_exists_le hP _ _).trans ?_
    calc _ ≤ ∑ _p ∈ 𝒮, 2 * Real.exp (-(t ^ 2 / (2 * (Fintype.card V + t)))) :=
          sum_le_sum fun p _ => pProb_deg_dev_le E h0.le h1 p.1 p.2 ht
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hall := (pProb_or_le hP (Bad E ρ J d) _).trans
    (add_le_add (pProb_bad_le E h0 h1 hd) hdeg)
  obtain ⟨ω, -, hω⟩ := exists_of_pProb_lt_one hP (lt_of_le_of_lt hall hcount)
  push_neg at hω
  refine ⟨rset E ω, rset_subset E ω, robust_of_not_bad hω.1, fun p hp => hω.2 p hp⟩

end BKLOTGen.ResKr
