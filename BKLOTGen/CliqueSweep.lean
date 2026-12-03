/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# The potential sweep for clique matchings (towards Lemma 9.1 of BKLOT for `K_r`)

Apices `x ∈ U` have neighbourhoods `N x`; for each apex a *provider* gives, as long as the edges
`F` already used meet every `y ∈ N x` at most `s₁` times inside `N x`, an edge set `M` inside
`N x`, avoiding `F`, with at most `L` edges at every vertex inside `N x`, satisfying an abstract
property `Good x M` (in the application: `M` is the edge set of a perfect `K_{r-1}`-matching of
`N x`, `L = r - 2`), and *spread*: for every nonnegative weight `w`,
`∑_{y, z ∈ N x} [yz ∈ M] w y z ≤ β ∑_{y, z ∈ N x} w y z`.

The apices are processed one at a time. With `cnt R y` the number of remaining apices whose
neighbourhood contains `y`, the pessimistic estimator

`pot F R = ∑_{x ∈ R} ∑_{y ∈ N x} 2 ^ (used degree of y inside N x) · (1 + q) ^ cnt R y`

does not increase when `2^L β |N x ∩ N x'| ≤ q` (`pot_step`): a vertex `y ∈ N x₀` gains at most
`m ≤ L` used edges inside `N x` and `2 ^ m ≤ 1 + 2 ^ L m`, while its factor `(1 + q)^cnt` drops by
`1 + q`. Hence if `pot ∅ U < 2 ^ (s₁ + 1)` all apices are served, pairwise edge-disjointly
(`sweep`). This generalizes the partner-involution sweep of the `r = 3` entry (`BKLOT.Sweep`,
`L = 1`) and replaces the random greedy choice of Lemma 9.1 of BKLOT.
-/

@[expose] public section

open Finset

namespace BKLOTGen.CSweep

variable {V : Type*} [DecidableEq V]

/-- The indicator of a proposition, as a real number. -/
noncomputable def chi (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

theorem chi_nonneg (P : Prop) [Decidable P] : 0 ≤ chi P := by
  unfold chi; split_ifs <;> norm_num

/-- The number of edges of `F` from `y` into `T`. -/
def dgIn (F : Finset (Sym2 V)) (y : V) (T : Finset V) : ℕ := #(T.filter fun z => s(y, z) ∈ F)

/-- The number of apices of `R` whose neighbourhood contains `y`. -/
def cnt (N : V → Finset V) (R : Finset V) (y : V) : ℕ := #(R.filter fun x => y ∈ N x)

/-- The pessimistic estimator. -/
noncomputable def pot (N : V → Finset V) (q : ℝ) (F : Finset (Sym2 V)) (R : Finset V) : ℝ :=
  ∑ x ∈ R, ∑ y ∈ N x, (2 : ℝ) ^ dgIn F y (N x) * (1 + q) ^ cnt N R y

theorem dgIn_union_le (F M : Finset (Sym2 V)) (y : V) (T : Finset V) :
    dgIn (F ∪ M) y T ≤ dgIn F y T + dgIn M y T := by
  unfold dgIn
  calc #(T.filter fun z => s(y, z) ∈ F ∪ M)
      = #((T.filter fun z => s(y, z) ∈ F) ∪ T.filter fun z => s(y, z) ∈ M) := by
        rw [← filter_or]; simp only [mem_union]
    _ ≤ _ := card_union_le _ _

theorem dgIn_eq_zero {M : Finset (Sym2 V)} {N₀ : Finset V} (hM : ∀ e ∈ M, ∀ v ∈ e, v ∈ N₀)
    {y : V} (hy : y ∉ N₀) (T : Finset V) : dgIn M y T = 0 := by
  unfold dgIn
  rw [card_eq_zero, filter_eq_empty_iff]
  intro z _ hz
  exact hy (hM _ hz y (Sym2.mem_mk_left _ _))

theorem dgIn_le_of_inside {M : Finset (Sym2 V)} {N₀ : Finset V} (hM : ∀ e ∈ M, ∀ v ∈ e, v ∈ N₀)
    (y : V) (T : Finset V) : dgIn M y T ≤ dgIn M y N₀ := by
  unfold dgIn
  refine card_le_card fun z hz => ?_
  obtain ⟨-, hz⟩ := mem_filter.1 hz
  exact mem_filter.2 ⟨hM _ hz z (Sym2.mem_mk_right _ _), hz⟩

theorem dgIn_eq_sum {M : Finset (Sym2 V)} {N₀ : Finset V} (hM : ∀ e ∈ M, ∀ v ∈ e, v ∈ N₀)
    (y : V) (T : Finset V) :
    (dgIn M y T : ℝ) = ∑ z ∈ N₀, chi (z ∈ T) * chi (s(y, z) ∈ M) := by
  have h : T.filter (fun z => s(y, z) ∈ M) = N₀.filter (fun z => z ∈ T ∧ s(y, z) ∈ M) := by
    ext z
    simp only [mem_filter]
    exact ⟨fun h => ⟨hM _ h.2 z (Sym2.mem_mk_right _ _), h⟩, fun h => h.2⟩
  unfold dgIn
  rw [h, card_filter]
  push_cast
  refine sum_congr rfl fun z _ => ?_
  unfold chi
  by_cases h1 : z ∈ T <;> by_cases h2 : s(y, z) ∈ M <;> simp [h1, h2]

theorem cnt_erase_mem {N : V → Finset V} {R : Finset V} {x₀ y : V} (hx₀ : x₀ ∈ R)
    (hy : y ∈ N x₀) : cnt N (R.erase x₀) y + 1 = cnt N R y := by
  unfold cnt
  rw [filter_erase]
  exact card_erase_add_one (mem_filter.2 ⟨hx₀, hy⟩)

theorem cnt_erase_not {N : V → Finset V} {R : Finset V} {x₀ y : V} (hy : y ∉ N x₀) :
    cnt N (R.erase x₀) y = cnt N R y := by
  unfold cnt
  congr 1
  ext x
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨-, hx⟩, h⟩; exact ⟨hx, h⟩
  · rintro ⟨hx, h⟩; exact ⟨⟨fun e => hy (e ▸ h), hx⟩, h⟩

theorem two_pow_le {m L : ℕ} (h : m ≤ L) : (2 : ℝ) ^ m ≤ 1 + 2 ^ L * m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h1 : (2 : ℝ) ^ m ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) h
    have h2 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h3 : (0 : ℝ) ≤ 2 ^ L := by positivity
    nlinarith

theorem sum_chi_swap (s t : Finset V) (g : V → ℝ) :
    ∑ y ∈ s, chi (y ∈ t) * g y = ∑ y ∈ t, chi (y ∈ s) * g y := by
  simp only [chi, ite_mul, one_mul, zero_mul]
  rw [← sum_filter, ← sum_filter, filter_mem_eq_inter, filter_mem_eq_inter, inter_comm]

theorem card_inter_eq_sum (s t : Finset V) : ((#(s ∩ t) : ℕ) : ℝ) = ∑ z ∈ s, chi (z ∈ t) := by
  simp only [chi]
  rw [sum_boole, filter_mem_eq_inter]

/-- The weight used in the step at the apex `x₀`. -/
noncomputable def wt (N : V → Finset V) (q : ℝ) (F : Finset (Sym2 V)) (R : Finset V) (x₀ y z : V) :
    ℝ :=
  ∑ x ∈ R.erase x₀, chi (y ∈ N x) * chi (z ∈ N x) * ((2 : ℝ) ^ dgIn F y (N x) * (1 + q) ^ cnt N R y)

theorem wt_nonneg {q : ℝ} (hq : 0 ≤ q) (N : V → Finset V) (F : Finset (Sym2 V)) (R : Finset V)
    (x₀ y z : V) : 0 ≤ wt N q F R x₀ y z :=
  sum_nonneg fun x _ => mul_nonneg (mul_nonneg (chi_nonneg _) (chi_nonneg _))
    (by have : (0 : ℝ) ≤ 1 + q := by linarith
        positivity)

/-- One apex step: the term bound. -/
theorem term_step {q : ℝ} (hq : 0 ≤ q) {N : V → Finset V} {R : Finset V} {x₀ : V} (hx₀ : x₀ ∈ R)
    {F M : Finset (Sym2 V)} {L : ℕ} (hMin : ∀ e ∈ M, ∀ v ∈ e, v ∈ N x₀)
    (hdeg : ∀ y ∈ N x₀, dgIn M y (N x₀) ≤ L) (x y : V) :
    (1 + q) * ((2 : ℝ) ^ dgIn (F ∪ M) y (N x) * (1 + q) ^ cnt N (R.erase x₀) y) ≤
      (1 + q) * ((2 : ℝ) ^ dgIn F y (N x) * (1 + q) ^ cnt N R y) +
        chi (y ∈ N x₀) * (((2 : ℝ) ^ dgIn F y (N x) * (1 + q) ^ cnt N R y) *
          (2 ^ L * (dgIn M y (N x) : ℝ) - q)) := by
  have h1q : (0 : ℝ) < 1 + q := by linarith
  have hU := dgIn_union_le F M y (N x)
  by_cases hy : y ∈ N x₀
  · have hm : dgIn M y (N x) ≤ L := (dgIn_le_of_inside hMin y (N x)).trans (hdeg y hy)
    have hc := cnt_erase_mem (N := N) hx₀ hy
    have hpow : (1 + q) ^ cnt N R y = (1 + q) ^ cnt N (R.erase x₀) y * (1 + q) := by
      rw [← hc, pow_succ]
    have h2 : (2 : ℝ) ^ dgIn (F ∪ M) y (N x) ≤ 2 ^ dgIn F y (N x) * (1 + 2 ^ L * dgIn M y (N x)) :=
      calc (2 : ℝ) ^ dgIn (F ∪ M) y (N x) ≤ 2 ^ (dgIn F y (N x) + dgIn M y (N x)) :=
            pow_le_pow_right₀ (by norm_num) hU
        _ = 2 ^ dgIn F y (N x) * 2 ^ dgIn M y (N x) := pow_add _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (two_pow_le hm) (by positivity)
    have hP : (0 : ℝ) ≤ (1 + q) ^ cnt N (R.erase x₀) y := by positivity
    simp only [chi, if_pos hy, one_mul]
    rw [hpow]
    have := mul_le_mul_of_nonneg_right h2 (mul_nonneg h1q.le hP)
    nlinarith [this]
  · have h0 := dgIn_eq_zero hMin hy (N x)
    rw [cnt_erase_not hy]
    simp only [chi, if_neg hy, zero_mul, add_zero]
    have h2 : (2 : ℝ) ^ dgIn (F ∪ M) y (N x) ≤ 2 ^ dgIn F y (N x) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hP : (0 : ℝ) ≤ (1 + q) ^ cnt N R y := by positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hP) h1q.le

/-- **The pessimistic estimator does not increase.** -/
theorem pot_step {q β : ℝ} (hq : 0 ≤ q) (hβ : 0 ≤ β) {N : V → Finset V} {R : Finset V} {x₀ : V}
    (hx₀ : x₀ ∈ R) {F M : Finset (Sym2 V)} {L : ℕ} (hMin : ∀ e ∈ M, ∀ v ∈ e, v ∈ N x₀)
    (hdeg : ∀ y ∈ N x₀, dgIn M y (N x₀) ≤ L)
    (hspread : ∑ y ∈ N x₀, ∑ z ∈ N x₀, chi (s(y, z) ∈ M) * wt N q F R x₀ y z ≤
      β * ∑ y ∈ N x₀, ∑ z ∈ N x₀, wt N q F R x₀ y z)
    (hcodeg : ∀ x ∈ R.erase x₀, 2 ^ L * β * (#(N x₀ ∩ N x) : ℝ) ≤ q) :
    pot N q (F ∪ M) (R.erase x₀) ≤ pot N q F R := by
  set R' := R.erase x₀
  set N₀ := N x₀
  set A : V → V → ℝ := fun x y => (2 : ℝ) ^ dgIn F y (N x) * (1 + q) ^ cnt N R y with hA
  have hA0 : ∀ x y, 0 ≤ A x y := fun x y => by
    have : (0 : ℝ) ≤ 1 + q := by linarith
    positivity
  set m : V → V → ℝ := fun x y => (dgIn M y (N x) : ℝ) with hm
  have h1q : (0 : ℝ) < 1 + q := by linarith
  -- the sum of the correction terms is nonpositive
  set w : V → V → ℝ := fun y z => ∑ x ∈ R', chi (y ∈ N x) * chi (z ∈ N x) * A x y with hw
  have hS1 : ∑ x ∈ R', ∑ y ∈ N₀, chi (y ∈ N x) * (A x y * m x y) =
      ∑ y ∈ N₀, ∑ z ∈ N₀, chi (s(y, z) ∈ M) * w y z := by
    calc _ = ∑ x ∈ R', ∑ y ∈ N₀, ∑ z ∈ N₀,
          chi (y ∈ N x) * chi (z ∈ N x) * chi (s(y, z) ∈ M) * A x y := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
          simp only [hm]
          rw [dgIn_eq_sum hMin y (N x), mul_sum, mul_sum]
          exact sum_congr rfl fun z _ => by ring
      _ = ∑ y ∈ N₀, ∑ x ∈ R', ∑ z ∈ N₀,
          chi (y ∈ N x) * chi (z ∈ N x) * chi (s(y, z) ∈ M) * A x y := sum_comm
      _ = ∑ y ∈ N₀, ∑ z ∈ N₀, ∑ x ∈ R',
          chi (y ∈ N x) * chi (z ∈ N x) * chi (s(y, z) ∈ M) * A x y :=
          sum_congr rfl fun y _ => sum_comm
      _ = _ := by
          refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
          simp only [hw]
          rw [mul_sum]
          exact sum_congr rfl fun x _ => by ring
  have hS2 : ∑ y ∈ N₀, ∑ z ∈ N₀, w y z =
      ∑ x ∈ R', ∑ y ∈ N₀, chi (y ∈ N x) * (A x y * (#(N₀ ∩ N x) : ℝ)) := by
    calc _ = ∑ y ∈ N₀, ∑ x ∈ R', ∑ z ∈ N₀, chi (y ∈ N x) * chi (z ∈ N x) * A x y :=
          sum_congr rfl fun y _ => by simp only [hw]; exact sum_comm
      _ = ∑ x ∈ R', ∑ y ∈ N₀, ∑ z ∈ N₀, chi (y ∈ N x) * chi (z ∈ N x) * A x y := sum_comm
      _ = _ := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
          rw [card_inter_eq_sum, mul_sum, mul_sum]
          exact sum_congr rfl fun z _ => by ring
  have hcorr : ∑ x ∈ R', ∑ y ∈ N₀, chi (y ∈ N x) * (A x y * (2 ^ L * m x y - q)) ≤ 0 := by
    have e : ∑ x ∈ R', ∑ y ∈ N₀, chi (y ∈ N x) * (A x y * (2 ^ L * m x y - q)) =
        2 ^ L * (∑ x ∈ R', ∑ y ∈ N₀, chi (y ∈ N x) * (A x y * m x y)) -
          ∑ x ∈ R', ∑ y ∈ N₀, chi (y ∈ N x) * (A x y * q) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [e, hS1]
    have hsp : ∑ y ∈ N₀, ∑ z ∈ N₀, chi (s(y, z) ∈ M) * w y z ≤ β * ∑ y ∈ N₀, ∑ z ∈ N₀, w y z :=
      hspread
    rw [hS2] at hsp
    have h3 : 2 ^ L * (β * ∑ x ∈ R', ∑ y ∈ N₀, chi (y ∈ N x) * (A x y * (#(N₀ ∩ N x) : ℝ))) ≤
        ∑ x ∈ R', ∑ y ∈ N₀, chi (y ∈ N x) * (A x y * q) := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun x hx => ?_
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun y _ => ?_
      have hc := hcodeg x hx
      have hχA : 0 ≤ chi (y ∈ N x) * A x y := mul_nonneg (chi_nonneg _) (hA0 x y)
      have := mul_le_mul_of_nonneg_left hc hχA
      nlinarith [this]
    have h2L : (0 : ℝ) ≤ 2 ^ L := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsp h2L]
  -- termwise
  have hterm : ∀ x ∈ R', (1 + q) * ∑ y ∈ N x, (2 : ℝ) ^ dgIn (F ∪ M) y (N x) *
      (1 + q) ^ cnt N R' y ≤ (1 + q) * ∑ y ∈ N x, A x y +
        ∑ y ∈ N₀, chi (y ∈ N x) * (A x y * (2 ^ L * m x y - q)) := by
    intro x _
    rw [← sum_chi_swap (N x) N₀ (fun y => A x y * (2 ^ L * m x y - q)), mul_sum, mul_sum,
      ← sum_add_distrib]
    exact sum_le_sum fun y _ => term_step hq hx₀ hMin hdeg x y
  have hmain : (1 + q) * pot N q (F ∪ M) R' ≤ (1 + q) * pot N q F R := by
    calc (1 + q) * pot N q (F ∪ M) R'
        = ∑ x ∈ R', (1 + q) * ∑ y ∈ N x, (2 : ℝ) ^ dgIn (F ∪ M) y (N x) *
            (1 + q) ^ cnt N R' y := by rw [pot, mul_sum]
      _ ≤ ∑ x ∈ R', ((1 + q) * ∑ y ∈ N x, A x y +
            ∑ y ∈ N₀, chi (y ∈ N x) * (A x y * (2 ^ L * m x y - q))) := sum_le_sum hterm
      _ = (1 + q) * ∑ x ∈ R', ∑ y ∈ N x, A x y +
            ∑ x ∈ R', ∑ y ∈ N₀, chi (y ∈ N x) * (A x y * (2 ^ L * m x y - q)) := by
          rw [sum_add_distrib, mul_sum]
      _ ≤ (1 + q) * ∑ x ∈ R', ∑ y ∈ N x, A x y := by linarith [hcorr]
      _ ≤ (1 + q) * pot N q F R := by
          refine mul_le_mul_of_nonneg_left ?_ h1q.le
          exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
            (fun x _ _ => sum_nonneg fun y _ => hA0 x y)
  exact le_of_mul_le_mul_left hmain h1q

theorem used_le_of_pot {q : ℝ} (hq : 0 ≤ q) {N : V → Finset V} {F : Finset (Sym2 V)}
    {R : Finset V} {s₁ : ℕ} (hpot : pot N q F R < 2 ^ (s₁ + 1)) {x y : V} (hx : x ∈ R)
    (hy : y ∈ N x) : dgIn F y (N x) ≤ s₁ := by
  have h1q : (1 : ℝ) ≤ 1 + q := by linarith
  have hnn : ∀ x' y', (0 : ℝ) ≤ (2 : ℝ) ^ dgIn F y' (N x') * (1 + q) ^ cnt N R y' :=
    fun _ _ => by positivity
  have h1 : (2 : ℝ) ^ dgIn F y (N x) ≤ pot N q F R :=
    calc (2 : ℝ) ^ dgIn F y (N x) ≤ (2 : ℝ) ^ dgIn F y (N x) * (1 + q) ^ cnt N R y :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1q)
      _ ≤ ∑ y' ∈ N x, (2 : ℝ) ^ dgIn F y' (N x) * (1 + q) ^ cnt N R y' :=
          single_le_sum (fun y' _ => hnn x y') hy
      _ ≤ pot N q F R :=
          single_le_sum (f := fun x' => ∑ y' ∈ N x', (2 : ℝ) ^ dgIn F y' (N x') *
            (1 + q) ^ cnt N R y') (fun x' _ => sum_nonneg fun y' _ => hnn x' y') hx
  by_contra hc
  have : (2 : ℝ) ^ (s₁ + 1) ≤ 2 ^ dgIn F y (N x) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

/-- A provider of spread `Good` edge sets for the apex `x`. -/
def CProvider (N : V → Finset V) (Good : V → Finset (Sym2 V) → Prop) (L s₁ : ℕ) (β : ℝ)
    (x : V) : Prop :=
  ∀ F : Finset (Sym2 V), (∀ y ∈ N x, dgIn F y (N x) ≤ s₁) →
    ∀ w : V → V → ℝ, (∀ y z, 0 ≤ w y z) → ∃ M : Finset (Sym2 V), Good x M ∧ Disjoint M F ∧
      (∀ e ∈ M, ∀ v ∈ e, v ∈ N x) ∧ (∀ y ∈ N x, dgIn M y (N x) ≤ L) ∧
      ∑ y ∈ N x, ∑ z ∈ N x, chi (s(y, z) ∈ M) * w y z ≤ β * ∑ y ∈ N x, ∑ z ∈ N x, w y z

/-- **The sweep.** -/
theorem sweep {N : V → Finset V} {Good : V → Finset (Sym2 V) → Prop} {U : Finset V} {L s₁ : ℕ}
    {β q : ℝ} (hq : 0 ≤ q) (hβ : 0 ≤ β) (hprov : ∀ x ∈ U, CProvider N Good L s₁ β x)
    (hcodeg : ∀ x ∈ U, ∀ x' ∈ U, x ≠ x' → 2 ^ L * β * (#(N x ∩ N x') : ℝ) ≤ q) :
    ∀ R ⊆ U, ∀ F : Finset (Sym2 V), pot N q F R < 2 ^ (s₁ + 1) →
      ∃ M : V → Finset (Sym2 V), (∀ x ∈ R, Good x (M x)) ∧
        (∀ x ∈ R, ∀ x' ∈ R, x ≠ x' → Disjoint (M x) (M x')) ∧ ∀ x ∈ R, Disjoint (M x) F := by
  intro R
  induction R using Finset.strongInduction with
  | _ R ih =>
    intro hRU F hpot
    rcases R.eq_empty_or_nonempty with rfl | hRne
    · exact ⟨fun _ => ∅, by simp, by simp, by simp⟩
    obtain ⟨x₀, hx₀⟩ := hRne
    have hx₀U : x₀ ∈ U := hRU hx₀
    obtain ⟨M₀, hgood, hMF, hMin, hdeg, hspread⟩ :=
      hprov x₀ hx₀U F (fun y hy => used_le_of_pot hq hpot hx₀ hy) (wt N q F R x₀)
        (wt_nonneg hq N F R x₀)
    have hstep : pot N q (F ∪ M₀) (R.erase x₀) ≤ pot N q F R :=
      pot_step hq hβ hx₀ hMin hdeg hspread (fun x hx => hcodeg x₀ hx₀U x
        (hRU (mem_of_mem_erase hx)) (ne_of_mem_erase hx).symm)
    obtain ⟨M, hgoodR, hpair, hdisj⟩ := ih (R.erase x₀) (erase_ssubset hx₀)
      (fun z hz => hRU (mem_of_mem_erase hz)) (F ∪ M₀) (lt_of_le_of_lt hstep hpot)
    refine ⟨Function.update M x₀ M₀, fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
    · by_cases hxx : x = x₀
      · subst hxx; rw [Function.update_self]; exact hgood
      · rw [Function.update_of_ne hxx]; exact hgoodR x (mem_erase.2 ⟨hxx, hx⟩)
    · by_cases hxx : x = x₀
      · subst hxx
        have hyE : y ∈ R.erase x := mem_erase.2 ⟨fun h => hxy h.symm, hy⟩
        rw [Function.update_self, Function.update_of_ne (fun h => hxy h.symm)]
        exact ((hdisj y hyE).mono_right subset_union_right).symm
      · by_cases hyy : y = x₀
        · subst hyy
          have hxE : x ∈ R.erase y := mem_erase.2 ⟨hxx, hx⟩
          rw [Function.update_self, Function.update_of_ne hxx]
          exact (hdisj x hxE).mono_right subset_union_right
        · rw [Function.update_of_ne hxx, Function.update_of_ne hyy]
          exact hpair x (mem_erase.2 ⟨hxx, hx⟩) y (mem_erase.2 ⟨hyy, hy⟩) hxy
    · by_cases hxx : x = x₀
      · subst hxx; rw [Function.update_self]; exact hMF
      · rw [Function.update_of_ne hxx]
        exact (hdisj x (mem_erase.2 ⟨hxx, hx⟩)).mono_right subset_union_left

end BKLOTGen.CSweep
