/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.FATSample

/-!
# Fractional ⇒ approximate: good samples

A sample `σ` is *good* (`Good`) if every sampled vertex `v` has, in every other class `j`, about
`m d(v, j)/n` neighbours in `σ j` (deviation at most `x m`). With `ρ = 1/(1 + x/4)` and
`k ≤ x m / 4`, the factorial-moment tail `BKLO.card_deviant_le_pow` gives (`card_bad_le`)

`#bad samples ≤ 2 r² m ρ^k · #samples`,

and `exists_m_tail` makes the right-hand side small for `k = ⌊x m / 4⌋` and `m` large.
-/

@[expose] public section

open Finset

namespace BKLOTGen.FA

set_option linter.unusedSectionVars false

variable {W : Type*} [Fintype W] [DecidableEq W] {r : ℕ}

/-! ### The tail of one class -/

/-- The deviation threshold `⌊(d/n + x) m⌋ + 1`. -/
noncomputable def yth (d n m : ℕ) (x : ℝ) : ℕ := ⌊((d : ℝ) / n + x) * m⌋₊ + 1

theorem tail_le {A T : Finset W} (hTA : T ⊆ A) {n m k : ℕ} (hA : #A = n) (hmn : m ≤ n)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hk : (k : ℝ) ≤ x * m / 4) :
    (#((A.powersetCard m).filter fun U => yth #T n m x ≤ #(T ∩ U)) : ℝ) ≤
      (1 / (1 + x / 4)) ^ k * (n.choose m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0
    have hk0 : k = 0 := by
      have : (k : ℝ) ≤ 0 := by simpa using hk
      exact_mod_cast le_antisymm this (Nat.cast_nonneg k)
    subst hk0
    simp only [pow_zero, one_mul]
    rw [← hA]
    exact_mod_cast (card_le_card (filter_subset _ _)).trans (by rw [card_powersetCard])
  have hnpos : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hdn : #T ≤ n := hA ▸ card_le_card hTA
  set d := #T with hd
  set y := yth d n m x with hy
  have hmr : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hz : ((d : ℝ) / n + x) * m < y := by
    rw [hy, yth]; push_cast; exact Nat.lt_floor_add_one _
  have hkx : (k : ℝ) ≤ x * m := by nlinarith
  have hky' : (k : ℝ) ≤ y := by
    have : 0 ≤ (d : ℝ) / n * m := by positivity
    nlinarith
  have hky : k ≤ y := by exact_mod_cast hky'
  have hkm : k ≤ m := by
    have : (k : ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  have hkn : k ≤ n := hkm.trans hmn
  refine (BKLO.card_deviant_le_pow (ρ := 1 / (1 + x / 4)) hTA hkm hky (hA ▸ hkn) ?_).trans ?_
  · rw [hA]
    have hY : ((y + 1 - k : ℕ) : ℝ) = y + 1 - k := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hN : ((n + 1 - k : ℕ) : ℝ) = n + 1 - k := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hY, hN]
    set Y : ℝ := (y : ℝ) + 1 - k
    set Nn : ℝ := (n : ℝ) + 1 - k
    have hdr : (d : ℝ) ≤ n := by exact_mod_cast hdn
    -- `n Y ≥ (d + 3 x n / 4) m`
    have hY1 : ((d : ℝ) + 3 * x * n / 4) * m ≤ n * Y := by
      have h1 : ((d : ℝ) / n + x) * m * n = (d + x * n) * m := by field_simp
      have h2 : (d : ℝ) * m + x * n * m ≤ n * y := by
        have := mul_lt_mul_of_pos_right hz hnr
        nlinarith
      have h3 : (n : ℝ) * k ≤ x * n * m / 4 := by nlinarith
      nlinarith
    have hN1 : (n : ℝ) * (1 - x / 4) ≤ Nn := by
      have : (k : ℝ) ≤ x * n / 4 := by nlinarith
      simp only [Nn]; nlinarith
    have hYpos : 0 ≤ Y := by
      have : 0 ≤ ((d : ℝ) + 3 * x * n / 4) * m := by positivity
      nlinarith
    have hρ : (0 : ℝ) < 1 + x / 4 := by linarith
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hρ]
    -- `Y Nn ≥ Y n (1 - x/4) ≥ (d + 3xn/4) m (1 - x/4) ≥ d m (1 + x/4)`
    have h4 : Y * (n * (1 - x / 4)) ≤ Y * Nn := mul_le_mul_of_nonneg_left hN1 hYpos
    have h5 : ((d : ℝ) + 3 * x * n / 4) * m * (1 - x / 4) ≤ n * Y * (1 - x / 4) :=
      mul_le_mul_of_nonneg_right hY1 (by linarith)
    have h6 : (d : ℝ) * (1 + x / 4) ≤ ((d : ℝ) + 3 * x * n / 4) * (1 - x / 4) := by
      nlinarith [mul_le_mul_of_nonneg_left hdr hx0.le, mul_le_mul_of_nonneg_left hx1 hnr.le]
    have h7 : (d : ℝ) * (m : ℝ) * (1 + x / 4) ≤ ((d : ℝ) + 3 * x * n / 4) * m * (1 - x / 4) := by
      have := mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      linarith
    nlinarith
  · rw [hA]

/-! ### Good samples -/

/-- The neighbours of `v` in class `j`. -/
def Tn (part : W → Fin r) (E : Finset (Sym2 W)) (v : W) (j : Fin r) : Finset W :=
  (Vortex.cl part j).filter fun y => s(v, y) ∈ E

/-- The non-neighbours of `v` in class `j`. -/
def Tc (part : W → Fin r) (E : Finset (Sym2 W)) (v : W) (j : Fin r) : Finset W :=
  (Vortex.cl part j).filter fun y => s(v, y) ∉ E

/-- A good sample: no sampled vertex has a deviant degree into another class. -/
def Good (part : W → Fin r) (E : Finset (Sym2 W)) (n m : ℕ) (x : ℝ) (σ : Fin r → Finset W) :
    Prop :=
  ∀ v, v ∈ σ (part v) → ∀ j, j ≠ part v →
    #(Tn part E v j ∩ σ j) < yth #(Tn part E v j) n m x ∧
      #(Tc part E v j ∩ σ j) < yth #(Tc part E v j) n m x

theorem card_univ_eq (part : W → Fin r) {n : ℕ} (hn : ∀ i, #(Vortex.cl part i) = n) :
    Fintype.card W = r * n := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := part) (t := univ) (fun _ _ => mem_univ _)]
  simp only [Vortex.cl] at hn
  simp only [hn, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Few bad samples.** -/
theorem card_bad_le (part : W → Fin r) (E : Finset (Sym2 W)) {n m k : ℕ}
    (hn : ∀ i, #(Vortex.cl part i) = n) (hm1 : 1 ≤ m) (hmn : m ≤ n) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x ≤ 1) (hk : (k : ℝ) ≤ x * m / 4) [DecidablePred (Good part E n m x)] :
    (#((smp part m).filter fun σ => ¬ Good part E n m x σ) : ℝ) ≤
      2 * r ^ 2 * m * (1 / (1 + x / 4)) ^ k * #(smp part m) := by
  set ρk : ℝ := (1 / (1 + x / 4)) ^ k with hρk
  have hρ0 : 0 ≤ ρk := by positivity
  have hnpos : 0 < n := hm1.trans hmn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
  set S : W → Fin r → Finset (Fin r → Finset W) := fun v j =>
    ((smp part m).filter fun σ => v ∈ σ (part v) ∧ yth #(Tn part E v j) n m x ≤
        #(Tn part E v j ∩ σ j)) ∪
      ((smp part m).filter fun σ => v ∈ σ (part v) ∧ yth #(Tc part E v j) n m x ≤
        #(Tc part E v j ∩ σ j)) with hS
  have hsub : ((smp part m).filter fun σ => ¬ Good part E n m x σ) ⊆
      univ.biUnion fun v => (univ.erase (part v)).biUnion (S v) := by
    intro σ hσ
    rw [mem_filter] at hσ
    obtain ⟨hσs, hng⟩ := hσ
    unfold Good at hng
    push_neg at hng
    obtain ⟨v, hv, j, hj, hdev⟩ := hng
    refine mem_biUnion.2 ⟨v, mem_univ _, mem_biUnion.2 ⟨j, mem_erase.2 ⟨hj, mem_univ _⟩, ?_⟩⟩
    simp only [hS, mem_union, mem_filter]
    by_cases h1 : #(Tn part E v j ∩ σ j) < yth #(Tn part E v j) n m x
    · exact Or.inr ⟨hσs, hv, hdev h1⟩
    · exact Or.inl ⟨hσs, hv, not_lt.1 h1⟩
  have hSv : ∀ v, ∀ j ∈ univ.erase (part v), (#(S v j) : ℝ) ≤ 2 * ((m / n) * ρk * #(smp part m)) := by
    intro v j hj
    have hj' : j ≠ part v := (mem_erase.1 hj).1
    have hTn : Tn part E v j ⊆ Vortex.cl part j := filter_subset _ _
    have hTc : Tc part E v j ⊆ Vortex.cl part j := filter_subset _ _
    have h1 := card_dev_le part hn hm1 v hj' _ hρ0
      ((tail_le hTn (hn j) hmn hx0 hx1 hk).trans (le_of_eq (by rw [hρk])))
    have h2 := card_dev_le part hn hm1 v hj' _ hρ0
      ((tail_le hTc (hn j) hmn hx0 hx1 hk).trans (le_of_eq (by rw [hρk])))
    calc (#(S v j) : ℝ) ≤ #((smp part m).filter fun σ => v ∈ σ (part v) ∧
          yth #(Tn part E v j) n m x ≤ #(Tn part E v j ∩ σ j)) +
          #((smp part m).filter fun σ => v ∈ σ (part v) ∧ yth #(Tc part E v j) n m x ≤
            #(Tc part E v j ∩ σ j)) := by exact_mod_cast card_union_le _ _
      _ ≤ _ := by linarith
  have hcardW : (Fintype.card W : ℝ) = r * n := by exact_mod_cast card_univ_eq part hn
  calc (#((smp part m).filter fun σ => ¬ Good part E n m x σ) : ℝ)
      ≤ #(univ.biUnion fun v => (univ.erase (part v)).biUnion (S v)) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ v, ∑ j ∈ univ.erase (part v), (#(S v j) : ℝ) := by
        refine (Nat.cast_le.2 card_biUnion_le).trans ?_
        push_cast
        exact sum_le_sum fun v _ => by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _v : W, ∑ _j : Fin r, 2 * ((m / n) * ρk * #(smp part m)) := by
        refine sum_le_sum fun v _ => ?_
        refine (sum_le_sum (hSv v)).trans ?_
        exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
    _ = (Fintype.card W : ℝ) * r * (2 * ((m / n) * ρk * #(smp part m))) := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ = 2 * r ^ 2 * m * ρk * #(smp part m) := by
        rw [hcardW]; field_simp

/-! ### Consequences of goodness -/

theorem le_of_lt_yth {a d n m : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : a < yth d n m x) :
    (a : ℝ) ≤ ((d : ℝ) / n + x) * m := by
  rw [yth] at h
  have h1 : a ≤ ⌊((d : ℝ) / n + x) * m⌋₊ := by omega
  have h2 : (0 : ℝ) ≤ ((d : ℝ) / n + x) * m := by positivity
  exact (Nat.cast_le.2 h1).trans (Nat.floor_le h2)

/-- In a good sample, every sampled vertex has between `(d/n - x) m` and `(d/n + x) m`
neighbours in `σ j`, where `d = dcl E v j`. -/
theorem good_bounds {part : W → Fin r} {E : Finset (Sym2 W)} {n m : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hn : ∀ i, #(Vortex.cl part i) = n) (hnpos : 0 < n) {σ : Fin r → Finset W}
    (hσ : σ ∈ smp part m) (hg : Good part E n m x σ) {v : W} (hv : v ∈ σ (part v)) {j : Fin r}
    (hj : j ≠ part v) :
    (((Vortex.dcl part E v j : ℝ) / n - x) * m ≤ #((σ j).filter fun y => s(v, y) ∈ E)) ∧
      (#((σ j).filter fun y => s(v, y) ∈ E) : ℝ) ≤ ((Vortex.dcl part E v j : ℝ) / n + x) * m := by
  obtain ⟨h1, h2⟩ := hg v hv j hj
  have hsub := (mem_smp.1 hσ j).1
  have hcard := (mem_smp.1 hσ j).2
  have eN : Tn part E v j ∩ σ j = (σ j).filter fun y => s(v, y) ∈ E := by
    ext y; simp only [Tn, mem_inter, mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hsub h.1, h.2⟩, h.1⟩⟩
  have eC : Tc part E v j ∩ σ j = (σ j).filter fun y => s(v, y) ∉ E := by
    ext y; simp only [Tc, mem_inter, mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hsub h.1, h.2⟩, h.1⟩⟩
  have hd : #(Tn part E v j) = Vortex.dcl part E v j := rfl
  have hdc : #(Tc part E v j) + Vortex.dcl part E v j = n := by
    rw [← hn j, ← hd, add_comm]
    exact card_filter_add_card_filter_not _
  have hsplit := card_filter_add_card_filter_not (s := σ j) (fun y => s(v, y) ∈ E)
  rw [eN] at h1
  rw [eC] at h2
  have b1 := le_of_lt_yth hx h1
  have b2 := le_of_lt_yth hx h2
  rw [hd] at b1
  refine ⟨?_, b1⟩
  have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
  have e1 : (#(Tc part E v j) : ℝ) = n - Vortex.dcl part E v j := by
    have : (#(Tc part E v j) : ℝ) + Vortex.dcl part E v j = n := by exact_mod_cast hdc
    linarith
  have e2 : (#((σ j).filter fun y => s(v, y) ∈ E) : ℝ) +
      #((σ j).filter fun y => s(v, y) ∉ E) = m := by
    rw [← hcard]; exact_mod_cast hsplit
  rw [e1, sub_div, div_self hnr.ne'] at b2
  nlinarith

/-! ### Choosing the sample size -/

/-- For `k = ⌊x m / 4⌋` the bad fraction `2 r² m ρ^k` tends to `0`. -/
theorem exists_m_tail {x : ℝ} (hx0 : 0 < x) (r : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      2 * (r : ℝ) ^ 2 * m * (1 / (1 + x / 4)) ^ ⌊x * m / 4⌋₊ ≤ θ := by
  set y := x / 4 with hy
  have hy0 : 0 < y := by positivity
  refine ⟨⌈4 / y + 32 * (r : ℝ) ^ 2 / (θ * y ^ 4)⌉₊ + 1, fun m hm => ?_⟩
  have hm' : 4 / y + 32 * (r : ℝ) ^ 2 / (θ * y ^ 4) < m := by
    have := Nat.le_ceil (4 / y + 32 * (r : ℝ) ^ 2 / (θ * y ^ 4))
    have h2 : ((⌈4 / y + 32 * (r : ℝ) ^ 2 / (θ * y ^ 4)⌉₊ + 1 : ℕ) : ℝ) ≤ m := by
      exact_mod_cast hm
    push_cast at h2
    linarith
  have hA : 0 ≤ 32 * (r : ℝ) ^ 2 / (θ * y ^ 4) := by positivity
  have hm4 : 4 / y < m := by linarith
  have hmy : 4 < y * m := by rwa [div_lt_iff₀ hy0, mul_comm] at hm4
  have hmpos : (0 : ℝ) < m := by
    have : 0 < 4 / y := by positivity
    linarith
  set k := ⌊x * m / 4⌋₊ with hk
  have hkm : x * m / 4 = y * m := by rw [hy]; ring
  have hk1 : y * m < k + 1 := by rw [← hkm, hk]; exact Nat.lt_floor_add_one _
  set j := k / 2 with hj
  have hj2 : k ≤ 2 * j + 1 := by omega
  have hjr : y * m / 4 ≤ j := by
    have : (k : ℝ) ≤ 2 * j + 1 := by exact_mod_cast hj2
    nlinarith
  -- `(1 + y)^k ≥ (j y)²`
  have hpow : ((j : ℝ) * y) ^ 2 ≤ (1 + y) ^ k := by
    have h1 : 1 + (j : ℝ) * y ≤ (1 + y) ^ j := one_add_mul_le_pow (by linarith) j
    have h2 : ((j : ℝ) * y) ^ 2 ≤ ((1 + y) ^ j) ^ 2 := by
      have : 0 ≤ (j : ℝ) * y := by positivity
      exact pow_le_pow_left₀ this (by linarith) 2
    have h3 : ((1 + y) ^ j) ^ 2 ≤ (1 + y) ^ k := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    linarith
  have hpos : (0 : ℝ) < (1 + y) ^ k := by positivity
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ hpos]
  -- `2 r² m ≤ θ (y m / 4)² y² ≤ θ (j y)²`
  have h4y : 0 < 4 / y := by positivity
  have hbig : 32 * (r : ℝ) ^ 2 / (θ * y ^ 4) < m := by linarith
  have hbig' : 32 * (r : ℝ) ^ 2 < m * (θ * y ^ 4) := by
    rwa [div_lt_iff₀ (by positivity)] at hbig
  have hjy : y * m / 4 * y ≤ (j : ℝ) * y := mul_le_mul_of_nonneg_right hjr hy0.le
  have hjy2 : (y * m / 4 * y) ^ 2 ≤ ((j : ℝ) * y) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hjy 2
  have hfin : 2 * (r : ℝ) ^ 2 * m ≤ θ * (y * m / 4 * y) ^ 2 := by
    have : θ * (y * m / 4 * y) ^ 2 = m * (m * (θ * y ^ 4)) / 16 := by ring
    rw [this]
    nlinarith
  calc 2 * (r : ℝ) ^ 2 * m ≤ θ * (y * m / 4 * y) ^ 2 := hfin
    _ ≤ θ * ((j : ℝ) * y) ^ 2 := mul_le_mul_of_nonneg_left hjy2 hθ.le
    _ ≤ θ * (1 + y) ^ k := mul_le_mul_of_nonneg_left hpow hθ.le

end BKLOTGen.FA
