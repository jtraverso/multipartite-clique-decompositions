/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.DivRemovalKr
public import BKLOT.Vendor.Sampling

/-!
# Fractional ⇒ approximate: counting samples

A *sample* of an `r`-partite vertex set with classes `Vortex.cl part i` is a choice of an
`m`-subset `σ i` of every class (`smp part m`, all `C(n, m)^r` of them). This file counts the
samples containing a prescribed vertex set:

* `card_filter_smp`: constraints on the coordinates multiply;
* `cnt X`: the number of samples containing `X`; `cnt_insert_le`
  (`n · cnt (insert w X) ≤ m · cnt X`) and `cnt_pair` (`n² · cnt {u, v} = m² · #smp` for `u`, `v`
  in different classes);
* `card_dev_le`: samples containing `v` whose `j`-th coordinate is deviant.
-/

@[expose] public section

open Finset

namespace BKLOTGen.FA

set_option linter.unusedSectionVars false

variable {W : Type*} [Fintype W] [DecidableEq W] {r : ℕ}

/-- The samples: an `m`-subset of every class. -/
def smp (part : W → Fin r) (m : ℕ) : Finset (Fin r → Finset W) :=
  Fintype.piFinset fun i => (Vortex.cl part i).powersetCard m

theorem mem_smp {part : W → Fin r} {m : ℕ} {σ : Fin r → Finset W} :
    σ ∈ smp part m ↔ ∀ i, σ i ⊆ Vortex.cl part i ∧ #(σ i) = m := by
  simp only [smp, Fintype.mem_piFinset, mem_powersetCard]

theorem part_of_mem_smp {part : W → Fin r} {m : ℕ} {σ : Fin r → Finset W} (hσ : σ ∈ smp part m)
    {i : Fin r} {x : W} (hx : x ∈ σ i) : part x = i := by
  have := (mem_smp.1 hσ i).1 hx
  simpa [Vortex.cl] using this

/-- Constraints on the coordinates of a sample multiply. -/
theorem card_filter_smp (part : W → Fin r) (m : ℕ) (P : Fin r → Finset W → Prop)
    [∀ i, DecidablePred (P i)] :
    #((smp part m).filter fun σ => ∀ i, P i (σ i)) =
      ∏ i, #(((Vortex.cl part i).powersetCard m).filter (P i)) := by
  have : (smp part m).filter (fun σ => ∀ i, P i (σ i)) =
      Fintype.piFinset fun i => ((Vortex.cl part i).powersetCard m).filter (P i) := by
    ext σ
    simp only [smp, mem_filter, Fintype.mem_piFinset]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  rw [this, Fintype.card_piFinset]

theorem card_smp (part : W → Fin r) {m n : ℕ} (hn : ∀ i, #(Vortex.cl part i) = n) :
    #(smp part m) = n.choose m ^ r := by
  rw [smp, Fintype.card_piFinset]
  simp only [card_powersetCard, hn, prod_const, card_univ, Fintype.card_fin]

/-- The edge `e` lies inside the sample `σ`. -/
def InSE (part : W → Fin r) (σ : Fin r → Finset W) (e : Sym2 W) : Prop := ∀ x ∈ e, x ∈ σ (part x)

noncomputable instance (part : W → Fin r) (σ : Fin r → Finset W) : DecidablePred (InSE part σ) :=
  Classical.decPred _

/-! ### Samples containing a vertex set -/

/-- The number of samples containing `X`. -/
def cnt (part : W → Fin r) (m : ℕ) (X : Finset W) : ℕ :=
  #((smp part m).filter fun σ => ∀ x ∈ X, x ∈ σ (part x))

/-- The `i`-th factor of `cnt X`. -/
def fib (part : W → Fin r) (m : ℕ) (X : Finset W) (i : Fin r) : ℕ :=
  #(((Vortex.cl part i).powersetCard m).filter fun A => X.filter (fun x => part x = i) ⊆ A)

theorem cnt_eq_prod (part : W → Fin r) (m : ℕ) (X : Finset W) :
    cnt part m X = ∏ i, fib part m X i := by
  unfold cnt fib
  rw [← card_filter_smp part m (fun i A => X.filter (fun x => part x = i) ⊆ A)]
  congr 1
  refine filter_congr fun σ _ => ?_
  constructor
  · intro h i x hx
    rw [mem_filter] at hx
    rw [← hx.2]
    exact h x hx.1
  · intro h x hx
    exact h (part x) (mem_filter.2 ⟨hx, rfl⟩)

theorem cnt_anti (part : W → Fin r) (m : ℕ) {X Y : Finset W} (h : X ⊆ Y) :
    cnt part m Y ≤ cnt part m X := by
  unfold cnt
  refine card_le_card fun σ hσ => ?_
  rw [mem_filter] at hσ ⊢
  exact ⟨hσ.1, fun x hx => hσ.2 x (h hx)⟩

theorem cnt_empty (part : W → Fin r) (m : ℕ) : cnt part m ∅ = #(smp part m) := by
  unfold cnt
  congr 1
  exact filter_true_of_mem fun σ _ x hx => absurd hx (notMem_empty x)

theorem fib_insert_ne (part : W → Fin r) (m : ℕ) (X : Finset W) {w : W} {i : Fin r}
    (hi : part w ≠ i) : fib part m (insert w X) i = fib part m X i := by
  unfold fib
  rw [filter_insert, if_neg hi]

/-- `n (m-b) ≤ m (n-b)` for `b ≤ m ≤ n`. -/
theorem mul_sub_le_mul_sub {n m b : ℕ} (hbm : b ≤ m) (hmn : m ≤ n) :
    n * (m - b) ≤ m * (n - b) := by
  rw [Nat.mul_sub, Nat.mul_sub]
  have h1 : m * b ≤ n * b := Nat.mul_le_mul_right b hmn
  have h2 : n * b ≤ n * m := Nat.mul_le_mul_left n hbm
  rw [mul_comm m n]
  omega

theorem fib_insert_le (part : W → Fin r) {m n : ℕ} (hn : ∀ i, #(Vortex.cl part i) = n)
    (hmn : m ≤ n) {X : Finset W} {w : W} (hw : w ∉ X) :
    n * fib part m (insert w X) (part w) ≤ m * fib part m X (part w) := by
  unfold fib
  rw [filter_insert, if_pos rfl]
  set B := X.filter fun x => part x = part w with hB
  set A := Vortex.cl part (part w) with hA
  have hwB : w ∉ B := fun h => hw (mem_filter.1 h).1
  have hBA : B ⊆ A := fun x hx => by
    rw [mem_filter] at hx
    simp [hA, Vortex.cl, hx.2]
  have hwA : w ∈ A := by simp [hA, Vortex.cl]
  have hiA : insert w B ⊆ A := insert_subset hwA hBA
  have hAn : #A = n := hn _
  by_cases hb : #B + 1 ≤ m
  · have hins : #(insert w B) = #B + 1 := card_insert_of_notMem hwB
    rw [BKLO.card_powersetCard_filter_superset hiA (by omega),
      BKLO.card_powersetCard_filter_superset hBA (by omega), hins, hAn]
    set b := #B
    -- `(n-b) C(n-b-1, m-b-1) = (m-b) C(n-b, m-b)`
    have hkey : (n - b) * (n - (b + 1)).choose (m - (b + 1)) = (m - b) * (n - b).choose (m - b) := by
      have h := Nat.add_one_mul_choose_eq (n - (b + 1)) (m - (b + 1))
      have e1 : n - (b + 1) + 1 = n - b := by omega
      have e2 : m - (b + 1) + 1 = m - b := by omega
      rw [e1, e2] at h
      rw [h, mul_comm]
    have hpos : 0 < n - b := by omega
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc n * (n - (b + 1)).choose (m - (b + 1)) * (n - b)
        = n * ((n - b) * (n - (b + 1)).choose (m - (b + 1))) := by ring
      _ = n * (m - b) * (n - b).choose (m - b) := by rw [hkey]; ring
      _ ≤ m * (n - b) * (n - b).choose (m - b) :=
          Nat.mul_le_mul_right _ (mul_sub_le_mul_sub (by omega) hmn)
      _ = m * (n - b).choose (m - b) * (n - b) := by ring
  · have : ((A.powersetCard m).filter fun U => insert w B ⊆ U) = ∅ := by
      refine filter_eq_empty_iff.2 fun U hU hsub => ?_
      have h1 := card_le_card hsub
      rw [card_insert_of_notMem hwB, (mem_powersetCard.1 hU).2] at h1
      omega
    rw [this, card_empty, mul_zero]
    exact Nat.zero_le _

theorem fib_insert_eq (part : W → Fin r) {m n : ℕ} (hn : ∀ i, #(Vortex.cl part i) = n)
    (hm1 : 1 ≤ m) {X : Finset W} {w : W} (hX : ∀ x ∈ X, part x ≠ part w) :
    n * fib part m (insert w X) (part w) = m * fib part m X (part w) := by
  unfold fib
  rw [filter_insert, if_pos rfl]
  have hB : (X.filter fun x => part x = part w) = ∅ :=
    filter_eq_empty_iff.2 fun x hx => hX x hx
  rw [hB]
  have hwA : ({w} : Finset W) ⊆ Vortex.cl part (part w) := by
    simp [Vortex.cl]
  have h1 : ((Vortex.cl part (part w)).powersetCard m).filter (fun A => insert w ∅ ⊆ A) =
      ((Vortex.cl part (part w)).powersetCard m).filter (fun A => {w} ⊆ A) := rfl
  rw [h1, BKLO.card_powersetCard_filter_superset hwA (by simp; omega)]
  have h2 : ((Vortex.cl part (part w)).powersetCard m).filter (fun A => (∅ : Finset W) ⊆ A) =
      (Vortex.cl part (part w)).powersetCard m := filter_true_of_mem fun A _ => empty_subset A
  rw [h2, card_powersetCard, hn, card_singleton]
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0
    simp [Nat.choose_eq_zero_of_lt (show 0 < m by omega)]
  · have h := Nat.add_one_mul_choose_eq (n - 1) (m - 1)
    rw [Nat.sub_add_cancel hn0, Nat.sub_add_cancel hm1] at h
    rw [h, mul_comm]

theorem cnt_insert_le (part : W → Fin r) {m n : ℕ} (hn : ∀ i, #(Vortex.cl part i) = n)
    (hmn : m ≤ n) {X : Finset W} {w : W} (hw : w ∉ X) :
    n * cnt part m (insert w X) ≤ m * cnt part m X := by
  rw [cnt_eq_prod, cnt_eq_prod, Fintype.prod_eq_mul_prod_compl (part w),
    Fintype.prod_eq_mul_prod_compl (part w) (fib part m X)]
  have hrest : ∏ i ∈ {part w}ᶜ, fib part m (insert w X) i = ∏ i ∈ {part w}ᶜ, fib part m X i :=
    prod_congr rfl fun i hi => fib_insert_ne part m X fun h => by
      rw [mem_compl, mem_singleton] at hi
      exact hi h.symm
  rw [hrest, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (fib_insert_le part hn hmn hw)

theorem cnt_insert_eq (part : W → Fin r) {m n : ℕ} (hn : ∀ i, #(Vortex.cl part i) = n)
    (hm1 : 1 ≤ m) {X : Finset W} {w : W} (hX : ∀ x ∈ X, part x ≠ part w) :
    n * cnt part m (insert w X) = m * cnt part m X := by
  rw [cnt_eq_prod, cnt_eq_prod, Fintype.prod_eq_mul_prod_compl (part w),
    Fintype.prod_eq_mul_prod_compl (part w) (fib part m X)]
  have hw : w ∉ X := fun h => hX w h rfl
  have hrest : ∏ i ∈ {part w}ᶜ, fib part m (insert w X) i = ∏ i ∈ {part w}ᶜ, fib part m X i :=
    prod_congr rfl fun i hi => fib_insert_ne part m X fun h => by
      rw [mem_compl, mem_singleton] at hi
      exact hi h.symm
  rw [hrest, ← mul_assoc, ← mul_assoc, fib_insert_eq part hn hm1 hX]

/-- Two vertices of different classes lie in a fraction `(m/n)²` of the samples. -/
theorem cnt_pair (part : W → Fin r) {m n : ℕ} (hn : ∀ i, #(Vortex.cl part i) = n)
    (hm1 : 1 ≤ m) {u v : W} (huv : part u ≠ part v) :
    n ^ 2 * cnt part m {u, v} = m ^ 2 * #(smp part m) := by
  have h1 : n * cnt part m {u, v} = m * cnt part m {v} := by
    have := cnt_insert_eq part hn hm1 (X := {v}) (w := u) (by
      intro x hx
      rw [mem_singleton] at hx
      subst hx
      exact fun h => huv h.symm)
    simpa using this
  have h2 : n * cnt part m {v} = m * cnt part m ∅ := by
    have := cnt_insert_eq part hn hm1 (X := ∅) (w := v) (by simp)
    simpa using this
  rw [cnt_empty] at h2
  calc n ^ 2 * cnt part m {u, v} = n * (n * cnt part m {u, v}) := by ring
    _ = m * (n * cnt part m {v}) := by rw [h1]; ring
    _ = m ^ 2 * #(smp part m) := by rw [h2]; ring

/-! ### Samples with a deviant coordinate -/

/-- The samples containing `v` whose `j`-th coordinate satisfies `D` are at most a fraction
`(m/n) · ρk` of all samples, if `D` holds for at most a fraction `ρk` of the `m`-subsets of class
`j ≠ part v`. -/
theorem card_dev_le (part : W → Fin r) {m n : ℕ} (hn : ∀ i, #(Vortex.cl part i) = n)
    (hm1 : 1 ≤ m) (v : W) {j : Fin r} (hj : j ≠ part v) (D : Finset W → Prop) [DecidablePred D]
    {ρk : ℝ} (hρ : 0 ≤ ρk)
    (hD : (#(((Vortex.cl part j).powersetCard m).filter D) : ℝ) ≤ ρk * (n.choose m)) :
    (#((smp part m).filter fun σ => v ∈ σ (part v) ∧ D (σ j)) : ℝ) ≤
      (m / n) * ρk * #(smp part m) := by
  classical
  set P : Fin r → Finset W → Prop := fun i A => (i = part v → v ∈ A) ∧ (i = j → D A) with hP
  have hfilt : ((smp part m).filter fun σ => v ∈ σ (part v) ∧ D (σ j)) =
      (smp part m).filter fun σ => ∀ i, P i (σ i) := by
    refine filter_congr fun σ _ => ?_
    simp only [hP]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact ⟨fun h => h ▸ h1, fun h => h ▸ h2⟩
    · intro h
      exact ⟨(h (part v)).1 rfl, (h j).2 rfl⟩
  have hcard : #((smp part m).filter fun σ => ∀ i, P i (σ i)) =
      ∏ i, #(((Vortex.cl part i).powersetCard m).filter (P i)) := by
    convert card_filter_smp part m P
  rw [hfilt, hcard, card_smp part hn]
  set c : ℝ := (n.choose m : ℝ) with hc
  set g : Fin r → ℝ := fun i => (if i = part v then (m : ℝ) / n else 1) * (if i = j then ρk else 1)
    with hg
  have hnpos : 0 < n := by
    have : 0 < #(Vortex.cl part (part v)) := card_pos.2 ⟨v, by simp [Vortex.cl]⟩
    rw [hn] at this
    exact this
  have hfac : ∀ i, (#(((Vortex.cl part i).powersetCard m).filter (P i)) : ℝ) ≤ c * g i := by
    intro i
    by_cases hiv : i = part v
    · subst hiv
      have hij : ¬ part v = j := fun h => hj h.symm
      have hPi : ((Vortex.cl part (part v)).powersetCard m).filter (P (part v)) =
          ((Vortex.cl part (part v)).powersetCard m).filter (fun A => {v} ⊆ A) := by
        refine filter_congr fun A _ => ?_
        simp only [hP, hij, IsEmpty.forall_iff, and_true, true_imp_iff, singleton_subset_iff]
      rw [hPi, BKLO.card_powersetCard_filter_superset (by simp [Vortex.cl]) (by simp; omega),
        hn, card_singleton]
      simp only [hg, hc, ↓reduceIte, if_neg hij, mul_one]
      have h := Nat.add_one_mul_choose_eq (n - 1) (m - 1)
      rw [Nat.sub_add_cancel hnpos, Nat.sub_add_cancel hm1] at h
      have hr : ((n - 1).choose (m - 1) : ℝ) * n = (n.choose m : ℝ) * m := by
        rw [mul_comm]; exact_mod_cast h
      have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
      rw [mul_div_assoc', le_div_iff₀ hnr, hr]
    · by_cases hij : i = j
      · subst hij
        have hPi : ((Vortex.cl part i).powersetCard m).filter (P i) =
            ((Vortex.cl part i).powersetCard m).filter D := by
          refine filter_congr fun A _ => ?_
          simp only [hP, hiv, IsEmpty.forall_iff, true_and, true_imp_iff]
        rw [hPi]
        simp only [hg, hc, ↓reduceIte, if_neg hiv, one_mul]
        linarith [hD]
      · have hPi : ((Vortex.cl part i).powersetCard m).filter (P i) =
            (Vortex.cl part i).powersetCard m := by
          refine filter_true_of_mem fun A _ => ?_
          simp only [hP, hiv, hij, IsEmpty.forall_iff, and_self]
        rw [hPi, card_powersetCard, hn]
        simp only [hg, if_neg hiv, if_neg hij, mul_one, hc, le_refl]
  have hg0 : ∀ i, 0 ≤ g i := fun i => by
    simp only [hg]
    refine mul_nonneg ?_ ?_ <;> split_ifs <;> first | positivity | exact hρ | norm_num
  push_cast
  calc ∏ i, (#(((Vortex.cl part i).powersetCard m).filter (P i)) : ℝ)
      ≤ ∏ i, c * g i := prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => hfac i
    _ = c ^ r * ∏ i, g i := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    _ = (m / n) * ρk * c ^ r := by
        have : ∏ i, g i = (m / n) * ρk := by
          simp only [hg, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]
        rw [this]; ring

end BKLOTGen.FA
