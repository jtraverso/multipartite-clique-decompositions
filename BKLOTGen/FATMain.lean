/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.FATGlobal
public import BKLOTGen.Thresholds

/-!
# Fractional ⇒ approximate `K_r`-decompositions (Theorem 1.5 in threshold form)

**`approxThresholdLE_of_frac`**: for `r ≥ 3`, if `δ̂*_{K_r} ≤ δ` (`FracThresholdLE r δ`) then
`δ̂^η_{K_r} ≤ δ` for every `η > 0` (`ApproxThresholdLE r η δ`). This is the form of the
Haxell–Rödl theorem used in §4 of Barber–Kühn–Lo–Osthus–Taylor. The proof is regularity-free:
fractional decompositions of the graphs induced on random balanced samples of a fixed size `m`
(`FATLocal`), averaged over all samples, form a fractional packing with small weighted
codegrees, which the weighted nibble rounds (`FATGlobal`).
-/

@[expose] public section

open Finset SimpleGraph

namespace BKLOTGen.FA

set_option linter.unusedSectionVars false

/-- The arithmetic of the divisibility correction: `c = 4a + 4`, `X = 6a + 5`. -/
theorem room_nat {m D a : ℕ} (hD : 3 * m ≤ 4 * D) (ha : 300 * a ≤ m) (hm : 100 ≤ m) :
    (m - D) * ((4 * a + 4) + a + (a + 1)) + 2 * ((4 * a + 4) + a + (a + 1)) ^ 2 +
      2 * ((4 * a + 4) + a + (a + 1)) < D * (4 * a + 4) := by
  have e : (4 * a + 4) + a + (a + 1) = 6 * a + 5 := by ring
  rw [e]
  set t := m - D with ht
  have h4t : 4 * t ≤ m := by omega
  have h1 : 4 * (t * (6 * a + 5)) ≤ m * (6 * a + 5) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h4t
  have h2 : 4 * (2 * (6 * a + 5) ^ 2 + 2 * (6 * a + 5)) ≤ 288 * (a + 1) ^ 2 := by nlinarith
  have h3 : 48 * (a + 1) < m := by omega
  have h4 : 288 * (a + 1) ^ 2 < 6 * m * (a + 1) := by nlinarith
  have h5 : 12 * m * (a + 1) ≤ 4 * (D * (4 * a + 4)) := by nlinarith
  have h6 : m * (6 * a + 5) ≤ 6 * m * (a + 1) := by nlinarith
  nlinarith

theorem card_sym2_le (W : Type) [Fintype W] : (Fintype.card (Sym2 W) : ℝ) ≤
    (Fintype.card W : ℝ) ^ 2 := by
  rw [Sym2.card, Nat.choose_two_right]
  set N := Fintype.card W
  have : (N + 1) * (N + 1 - 1) / 2 ≤ N ^ 2 := by
    rw [Nat.add_sub_cancel]
    apply Nat.div_le_of_le_mul
    nlinarith
  exact_mod_cast this

theorem choose_two_le_sq (r : ℕ) : (r.choose 2 : ℝ) ≤ (r : ℝ) ^ 2 := by
  have : r.choose 2 ≤ r ^ 2 := by
    rw [Nat.choose_two_right]
    refine (Nat.div_le_self _ _).trans ?_
    rw [sq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  exact_mod_cast this

variable {W : Type} [Fintype W] [DecidableEq W] {r : ℕ}

theorem dcl_eq (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin r) (v : W) (j : Fin r) :
    Vortex.dcl part G.edgeFinset v j = #{u | G.Adj v u ∧ part u = j} := by
  unfold Vortex.dcl Vortex.cl
  congr 1
  ext u
  simp [and_comm]

set_option maxHeartbeats 2000000 in
/-- **Theorem 1.5 (Haxell–Rödl for `K_r`), threshold form**: `δ̂*_{K_r} ≤ δ` implies
`δ̂^η_{K_r} ≤ δ` for every `η > 0`. -/
theorem approxThresholdLE_of_frac (hr : 3 ≤ r) {δ : ℝ} (hfrac : FracThresholdLE r δ) {η : ℝ}
    (hη : 0 < η) : ApproxThresholdLE r η δ := by
  intro ε hε
  have hδ : 3 / 4 ≤ δ := by
    have h := fracThreshold_lower hr hfrac
    have : 1 / ((r : ℝ) + 1) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (3 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    linarith
  set R : ℝ := (r : ℝ) with hR
  have hR3 : (3 : ℝ) ≤ R := by rw [hR]; exact_mod_cast hr
  have hR0 : 0 < R := by linarith
  -- the nibble
  set β : ℝ := min (η / (4 * R ^ 2 * (1 + R ^ 2))) (1 / 2) with hβ
  have hβ0 : 0 < β := lt_min (by positivity) (by norm_num)
  have hβ1 : β ≤ 1 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨γ, hγ, C₀, hC₀, hnib⟩ :=
    Nibble.fracNibble_leUniform (r.choose 2) (by
      have : 3 ≤ r.choose 2 := by
        calc 3 = (3 : ℕ).choose 2 := by decide
          _ ≤ r.choose 2 := Nat.choose_le_choose 2 hr
      omega) β hβ0
  -- the deviation
  set x : ℝ := min (min (ε / 64) (η / (96 * R ^ 2))) (1 / 600) with hx
  have hx0 : 0 < x := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hxε : x ≤ ε / 64 := (min_le_left _ _).trans (min_le_left _ _)
  have hxη : x ≤ η / (96 * R ^ 2) := (min_le_left _ _).trans (min_le_right _ _)
  have hx600 : x ≤ 1 / 600 := min_le_right _ _
  have hx1 : x ≤ 1 := hx600.trans (by norm_num)
  set θ : ℝ := η / (4 * R ^ 2) with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨mt, hmt⟩ := exists_m_tail hx0 r hθ0
  obtain ⟨nf, hnf⟩ := hfrac (ε / 2) (by positivity)
  -- the sample size
  set m : ℕ := mt + nf + 100 + ⌈20 / ε⌉₊ + ⌈40 * R ^ 2 / η⌉₊ with hm
  have hm100 : 100 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmε : 20 / ε ≤ m := by
    have := Nat.le_ceil (20 / ε)
    have h2 : (⌈20 / ε⌉₊ : ℝ) ≤ m := by exact_mod_cast (show ⌈20 / ε⌉₊ ≤ m by omega)
    linarith
  have hmη : 40 * R ^ 2 / η ≤ m := by
    have := Nat.le_ceil (40 * R ^ 2 / η)
    have h2 : (⌈40 * R ^ 2 / η⌉₊ : ℝ) ≤ m := by exact_mod_cast (show ⌈40 * R ^ 2 / η⌉₊ ≤ m by omega)
    linarith
  have htail := hmt m (by omega)
  set k := ⌊x * m / 4⌋₊ with hk
  have hkx : (k : ℝ) ≤ x * m / 4 := Nat.floor_le (by positivity)
  set a : ℕ := ⌊2 * x * m⌋₊ with ha
  have ha2 : (a : ℝ) ≤ 2 * x * m := Nat.floor_le (by positivity)
  have ha1 : 2 * x * m < a + 1 := Nat.lt_floor_add_one _
  have ha300 : 300 * a ≤ m := by
    have : (300 : ℝ) * a ≤ m := by nlinarith
    exact_mod_cast this
  set D : ℕ := ⌈(δ + ε - x) * m⌉₊ with hD
  have hDr : (δ + ε - x) * m ≤ D := Nat.le_ceil _
  have hD34 : 3 * m ≤ 4 * D := by
    have : (3 : ℝ) * m ≤ 4 * D := by nlinarith
    exact_mod_cast this
  set X : ℕ := (4 * a + 4) + a + (a + 1) with hX
  have hXr : (X : ℝ) = 6 * a + 5 := by rw [hX]; push_cast; ring
  have hden : (δ + ε / 2) * m + (X : ℝ) ≤ D := by
    rw [hXr]
    have : 5 ≤ ε * m / 4 := by
      rw [div_le_iff₀ hε] at hmε; nlinarith
    nlinarith
  -- the threshold
  set n₀ : ℕ := m + ⌈m / γ⌉₊ + ⌈4 * R ^ 2 * C₀ / η⌉₊ with hn₀
  refine ⟨n₀, fun W _ _ G _ part n hn hDD => ?_⟩
  classical
  obtain ⟨hGp, hGdiv, hGn, hGdeg⟩ := hDD
  have hcl : ∀ i, #(Vortex.cl part i) = n := hGn
  have hmn : m ≤ n := by omega
  have hnpos : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hγn : (m : ℝ) / n ≤ γ := by
    have := Nat.le_ceil ((m : ℝ) / γ)
    have h2 : (⌈(m : ℝ) / γ⌉₊ : ℝ) ≤ n := by exact_mod_cast (show ⌈(m : ℝ) / γ⌉₊ ≤ n by omega)
    rw [div_le_iff₀ hnr]
    rw [div_le_iff₀ hγ] at this
    nlinarith
  have hC₀n : 4 * R ^ 2 * C₀ / η ≤ n := by
    have := Nat.le_ceil (4 * R ^ 2 * C₀ / η)
    have h2 : (⌈4 * R ^ 2 * C₀ / η⌉₊ : ℝ) ≤ n := by
      exact_mod_cast (show ⌈4 * R ^ 2 * C₀ / η⌉₊ ≤ n by omega)
    linarith
  -- degrees
  have hdeg' : ∀ v j, j ≠ part v → (δ + ε) * n ≤ Vortex.dcl part G.edgeFinset v j := by
    intro v j hj
    rw [dcl_eq]
    have := hGdeg v j hj
    convert this using 3
    ext u; simp [and_comm]
  have hdiv' : ∀ v j j', j ≠ part v → j' ≠ part v →
      Vortex.dcl part G.edgeFinset v j = Vortex.dcl part G.edgeFinset v j' := by
    intro v j j' hj hj'
    rw [dcl_eq, dcl_eq]
    exact hGdiv v j j' hj hj'
  -- good samples
  set E := G.edgeFinset with hE
  set Gd := (smp part m).filter (Good part E n m x) with hGd
  have hbad : (#(smp part m \ Gd) : ℝ) ≤ θ * #(smp part m) := by
    rw [hGd, ← filter_not]
    refine (card_bad_le part E hcl hm1 hmn hx0 hx1 hkx).trans ?_
    exact mul_le_mul_of_nonneg_right htail (Nat.cast_nonneg _)
  -- the local decompositions
  have hloc : ∀ σ, ∃ w : Finset W → ℝ, ∃ L : Finset (Sym2 W), σ ∈ Gd →
      (∀ K, 0 ≤ w K) ∧
      (∀ K, w K ≠ 0 → K ∈ G.cliqueFinset r ∧ ∀ y ∈ K, y ∈ σ (part y)) ∧
      L ⊆ G.edgeFinset ∧ (∀ e ∈ L, ∀ y ∈ e, y ∈ σ (part y)) ∧
      (∀ e ∈ G.edgeFinset,
        ∑ K ∈ G.cliqueFinset r with e ∈ edgesIn G K, w K = if e ∈ L then 1 else 0) ∧
      #(G.edgeFinset.filter (InSE part σ)) ≤ #L + r * m * r * X := by
    intro σ
    by_cases hσ : σ ∈ Gd
    · rw [hGd, mem_filter] at hσ
      obtain ⟨hσs, hσg⟩ := hσ
      have hb : ∀ v, v ∈ σ (part v) → ∀ j, j ≠ part v →
          ((Vortex.dcl part E v j : ℝ) / n - x) * m ≤ #((σ j).filter fun y => s(v, y) ∈ E) ∧
          (#((σ j).filter fun y => s(v, y) ∈ E) : ℝ) ≤ ((Vortex.dcl part E v j : ℝ) / n + x) * m :=
        fun v hv j hj => good_bounds (E := E) hx0.le hcl hnpos hσs hσg hv hj
      obtain ⟨w, L, h⟩ := local_frac G part hGp (mem_smp.1 hσs) (by omega) (D := D) (a := a)
        (c := 4 * a + 4) (δ' := δ + ε / 2)
        (fun v hv j hj => by
          have h1 := (hb v hv j hj).1
          have h2 := hdeg' v j hj
          have h3 : ((Vortex.dcl part E v j : ℝ) / n - x) * m ≥ (δ + ε - x) * m := by
            refine mul_le_mul_of_nonneg_right ?_ hmr.le
            rw [sub_le_sub_iff_right, le_div_iff₀ hnr]
            exact h2
          exact Nat.ceil_le.2 (h3.le.trans h1))
        (fun v hv j j' hj hj' => by
          have h1 := (hb v hv j hj).2
          have h2 := (hb v hv j' hj').1
          rw [hdiv' v j' j hj' hj] at h2
          by_contra hlt
          push_neg at hlt
          have : (#((σ j').filter fun y => s(v, y) ∈ G.edgeFinset) : ℝ) + a + 1 ≤
              #((σ j).filter fun y => s(v, y) ∈ G.edgeFinset) := by exact_mod_cast hlt
          nlinarith)
        (room_nat hD34 ha300 hm100) (by exact_mod_cast hden)
        (fun U _ _ G' _ part' hU => hnf U G' part' m (by omega) hU)
      exact ⟨w, L, fun _ => h⟩
    · exact ⟨0, ∅, fun h => absurd h hσ⟩
  choose wσ Lσ hprop using hloc
  obtain ⟨Dc, hDc, hDp, hunc⟩ := global_packing hr G part hGp hcl hm1 hmn Gd
    (filter_subset _ _) wσ Lσ (fun σ hσ => (hprop σ hσ).1) (fun σ hσ K hK => ((hprop σ hσ).2.1 K hK).2)
    (fun σ hσ => (hprop σ hσ).2.2.1) (fun σ hσ => (hprop σ hσ).2.2.2.2.1)
    (fun σ hσ => (hprop σ hσ).2.2.2.1) (fun σ hσ => (hprop σ hσ).2.2.2.2.2) hbad hβ0.le hβ1
    (fun K w h1 h2 h3 h4 => hnib K w h1 h2 h3 h4) hγn
  refine ⟨Dc, hDc, hDp, ?_⟩
  -- the final arithmetic
  have hunc' : (#(G.edgeFinset.filter fun e => ∀ t ∈ Dc, e ∉ edgesIn G t) : ℝ) =
      #(uncovered G Dc) := rfl
  rw [hunc']
  refine hunc.trans ?_
  set S : ℝ := ((Fintype.card (Sym2 W) : ℕ) : ℝ) with hSdef
  have hW : (Fintype.card W : ℝ) = R * n := by
    rw [hR]; exact_mod_cast FA.card_univ_eq part hcl
  have hS : S ≤ R ^ 2 * n ^ 2 := by
    rw [hSdef]
    refine (card_sym2_le W).trans (le_of_eq ?_)
    rw [hW]; ring
  have hES : (#G.edgeFinset : ℝ) ≤ S := by
    rw [hSdef]; exact_mod_cast card_le_univ _
  have hk₂ : (r.choose 2 : ℝ) ≤ R ^ 2 := choose_two_le_sq r
  have hβR : β * (1 + R ^ 2) * R ^ 2 ≤ η / 4 := by
    have : β ≤ η / (4 * R ^ 2 * (1 + R ^ 2)) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have hξ : ((r * m * r * X : ℕ) : ℝ) / m ^ 2 ≤ η / 4 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    rw [hXr, ← hR]
    have h1 : (6 * (a : ℝ) + 5) ≤ 12 * x * m + 5 := by linarith
    have h2 : 12 * x * R ^ 2 ≤ η / 8 := by
      rw [le_div_iff₀ (by positivity)] at hxη; nlinarith
    have h3 : 5 * R ^ 2 ≤ η / 8 * m := by
      rw [div_le_iff₀ hη] at hmη; nlinarith
    have h4 : R * m * R * (6 * a + 5) ≤ R ^ 2 * m * (12 * x * m + 5) := by
      have : R * m * R = R ^ 2 * m := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  have hθR : θ * R ^ 2 = η / 4 := by rw [hθ]; field_simp
  have hC : (r.choose 2 : ℝ) * C₀ ≤ η / 4 * n ^ 2 := by
    have h1 : R ^ 2 * C₀ ≤ η / 4 * n := by
      rw [div_le_iff₀ hη] at hC₀n; nlinarith
    have h2 : (n : ℝ) ≤ n ^ 2 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hk₂ hC₀.le]
  have hfirst : β * #G.edgeFinset + r.choose 2 * β * S ≤ η / 4 * n ^ 2 := by
    have h1 : β * #G.edgeFinset + r.choose 2 * β * S ≤ β * (1 + R ^ 2) * S := by
      nlinarith [mul_le_mul_of_nonneg_left hES hβ0.le, mul_le_mul_of_nonneg_right hk₂
        (mul_nonneg hβ0.le (by positivity : (0 : ℝ) ≤ S))]
    have h2 : β * (1 + R ^ 2) * S ≤ β * (1 + R ^ 2) * (R ^ 2 * n ^ 2) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    nlinarith
  rw [← hR]
  nlinarith [mul_le_mul_of_nonneg_right hξ (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)]

end BKLOTGen.FA
