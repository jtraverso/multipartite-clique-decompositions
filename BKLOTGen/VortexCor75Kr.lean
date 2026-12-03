/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.VortexCor75

/-!
# Corollary 7.5 (iv) for `K_r`: non-neighbours inside reserve neighbourhoods

`cor75_iv` gives relative density `1/2` of `y` inside `N_R(x, T)` (enough for matchings, `r = 3`).
For `K_r` the cover-down needs relative density close to `1` (`1 - 1/(2(r-2))` for the iterated
Hall of `CliqueMatching`). `cor75_iv_Kr` bounds the number of non-neighbours of `y` inside
`N_R(x, T)` (with respect to the edges left for the next level) by

`ρ (|T| - d_G(y, T)) + ρ (|T|/k + 1) + ρ² |T| + 2 α |T|`,

i.e. by `ρ` times the number of non-neighbours of `y` in `T` plus lower order terms, with no
density hypothesis. Since `|N_R(x,T)| ≥ ρ d_G(x, T) - α |T|`, under `1 - c + ε ≤ d_G(·, V_j)/n`
the relative non-density is about `(c + 1/k + ρ + O(α)) / (1 - c)`, which is at most
`1/(8(r-2))` for `c = 1/(16 r)`, `k ≥ 64 r`, `ρ ≤ 1/(64 r)` and `α` small.
-/

@[expose] public section

open Finset

namespace BKLOTGen.Vortex

variable {W : Type*} [Fintype W] [DecidableEq W] {nc : ℕ}

variable {part : W → Fin nc} {G : SimpleGraph W} [DecidableRel G.Adj] {n k ℓ : ℕ}
  {α ε ρ γ : ℝ} {Pt : ℕ → ℕ → Finset W} {R : ℕ → Finset (Sym2 W)}

/-- **Corollary 7.5 (iv) for `K_r`.** -/
theorem cor75_iv_Kr (h : Cor75Hyp part G (n := n) (k := k) (ℓ := ℓ) (α := α) (ε := ε)
    (ρ := ρ) (γ := γ) Pt R) {q : ℕ} (hq : q < ℓ) {i : ℕ} (hi : i < k ^ q) {x y : W}
    (hx : x ∈ Pt q i) {r : ℕ} (hr : r < k) {j : Fin nc}
    (hxU : x ∉ Pt (q + 1) (k * i + r)) (hyU : y ∈ Pt (q + 1) (k * i + r)) :
    (#(BKLOT.nbIn (R (q + 1)) x (cls part (Pt (q + 1) (k * i + r)) j)) : ℝ) -
        BKLOT.dg (if q + 1 < ℓ then BKLOT.crossE Pt k (q + 2) G.edgeFinset \ R (q + 2)
          else G.edgeFinset) y (BKLOT.nbIn (R (q + 1)) x (cls part (Pt (q + 1) (k * i + r)) j)) ≤
      ρ * (#(cls part (Pt (q + 1) (k * i + r)) j) -
          #((cls part (Pt (q + 1) (k * i + r)) j).filter (G.Adj y))) +
        ρ * (#(cls part (Pt (q + 1) (k * i + r)) j) / k + 1) +
        ρ ^ 2 * #(cls part (Pt (q + 1) (k * i + r)) j) +
        2 * α * #(cls part (Pt (q + 1) (k * i + r)) j) := by
  have hk0 : 0 < k := by have := h.hk; omega
  have hk16 : (16 : ℝ) ≤ k := by exact_mod_cast h.hk
  have hα := h.hα
  have hρ0 := h.hρ0
  have hρ := h.hρ
  have htl : k * i + r < k ^ (q + 1) := h.child_lt hi hr
  have hyS : y ∈ Pt q i := h.hsub q hq i hi r hr hyU
  have hb := h.bound hq hi hr j
  have hlev3 := h.level hq hi hx hyS hr j
  -- names
  obtain ⟨T, hT⟩ : ∃ T, T = cls part (Pt (q + 1) (k * i + r)) j := ⟨_, rfl⟩
  rw [← hT] at hb hlev3 ⊢
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ((#T : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hu] at hb ⊢
  have hu0 : 0 < u := lt_of_lt_of_le (div_pos (by norm_num) hα) hb.2
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = γ * #(Pt q i) := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; have := h.hγ0; positivity
  have heu : e ≤ α / 2 * u := by rw [he]; exact hb.1
  -- the neighbourhood of `x`
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = BKLOT.nbIn G.edgeFinset x T := ⟨_, rfl⟩
  obtain ⟨dx, hdx⟩ : ∃ dx : ℝ, dx = ((#T₀ : ℕ) : ℝ) := ⟨_, rfl⟩
  have hdxu : dx ≤ u := by
    rw [hdx, hu]; exact_mod_cast card_le_card (hT₀ ▸ BKLOT.nbIn_subset _ _ _ : T₀ ⊆ T)
  obtain ⟨dy, hdy⟩ : ∃ dy : ℝ, dy = ((#(T.filter (G.Adj y)) : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hdy]
  -- `y` has at least `dx + dy - u` neighbours in `T₀`
  have hyT₀ : dx + dy - u ≤ (BKLOT.dg G.edgeFinset y T₀ : ℝ) := by
    have hsub1 : T₀ ⊆ T := hT₀ ▸ BKLOT.nbIn_subset _ _ _
    have hsub2 : T.filter (G.Adj y) ⊆ T := filter_subset _ _
    have hci := BKLOT.card_inter_ge hsub1 hsub2
    have heq : T₀ ∩ T.filter (G.Adj y) = T₀.filter (G.Adj y) := by
      ext z
      simp only [mem_inter, mem_filter]
      constructor
      · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, hsub1 h1, h2⟩
    rw [heq] at hci
    rw [BKLOT.dg_edgeFinset]
    have h3 : ((#T₀ + #(T.filter (G.Adj y)) : ℕ) : ℝ) ≤
        ((#(T₀.filter (G.Adj y)) + #T : ℕ) : ℝ) := by exact_mod_cast hci
    push_cast at h3
    rw [hdx, hdy, hu]
    linarith
  -- the levels `q + 1`
  have hcx : (BKLOT.dg (BKLOT.crossE Pt k (q + 1) G.edgeFinset) x T : ℝ) = dx := by
    rw [hdx, hT₀, hT]
    unfold BKLOT.dg
    rw [h.nbIn_out hq hi hr hxU j]
  obtain ⟨hla, -, hlv⟩ := hlev3
  rw [hcx] at hla
  rw [hT, h.nbIn_out hq hi hr hxU j, ← hT, ← hT₀, ← he] at hlv
  rw [← he] at hla
  obtain ⟨T₁, hT₁⟩ : ∃ T₁, T₁ = BKLOT.nbIn (R (q + 1)) x T := ⟨_, rfl⟩
  rw [← hT₁] at hlv ⊢
  have hT₁c : ((#T₁ : ℕ) : ℝ) ≤ ρ * dx + e := by
    have : (BKLOT.dg (R (q + 1)) x T : ℝ) = ((#T₁ : ℕ) : ℝ) := by rw [hT₁]; rfl
    rw [abs_le, this] at hla
    linarith
  have hρdx : ρ * dx ≤ ρ * u := mul_le_mul_of_nonneg_left hdxu hρ0.le
  by_cases hlast : q + 1 < ℓ
  · rw [if_pos hlast]
    unfold BKLOT.nextE at hlv
    rw [if_pos hlast, abs_le] at hlv
    -- the reserve of level `q + 2`
    have hL := h.hR (q + 2) (by omega) (by omega)
    unfold LevelOK at hL
    simp only [show q + 2 - 1 = q + 1 by omega] at hL
    have htk : (k * i + r) / k = i := by
      rw [Nat.mul_add_div hk0, Nat.div_eq_of_lt hr, add_zero]
    have hT₁mem : T₁ ∈ nbrCells part Pt k (q + 2) (k * i + r) (R (q + 1)) := by
      refine mem_image.2 ⟨(x, j), mem_product.2 ⟨?_, mem_univ _⟩, ?_⟩
      · simp only [show q + 2 - 2 = q by omega, htk]; exact hx
      · rw [hT₁, hT]; rfl
    have hc := (hL.2 (k * i + r) htl y hyU y hyU).2 _ hT₁mem
    have hRsub : R (q + 2) ⊆ BKLOT.crossE Pt k (q + 2) G.edgeFinset := fun e he => (hL.1 e he).1
    have hsd := BKLOT.dg_sdiff_add hRsub y T₁
    -- the part of `y` at level `q + 2`
    obtain ⟨t', ht', hyY⟩ := (h.hlev (q + 2) (by omega)).2 y
    have hloss := BKLOT.dg_le_crossE G.edgeFinset (h.hlev (q + 2) (by omega)).1 ht' hyY T₀
    have ht'k : t' / k < k ^ (q + 1) := by
      rw [Nat.div_lt_iff_lt_mul hk0, ← pow_succ]; exact ht'
    have hpar : t' / k = k * i + r := by
      have hsubY : Pt (q + 2) t' ⊆ Pt (q + 1) (t' / k) := by
        have := h.hsub (q + 1) hlast (t' / k) ht'k (t' % k) (Nat.mod_lt _ hk0)
        rwa [Nat.div_add_mod] at this
      by_contra hne
      exact disjoint_left.1 ((h.hlev (q + 1) hlast.le).1 _ ht'k _ htl hne) (hsubY hyY) hyU
    have hY : #(T₀ ∩ Pt (q + 2) t') ≤ #(cls part (Pt (q + 2) t') j) := by
      refine card_le_card fun z hz => ?_
      obtain ⟨hz0, hzY⟩ := mem_inter.1 hz
      have hzT : z ∈ T := (hT₀ ▸ BKLOT.nbIn_subset _ _ _ : T₀ ⊆ T) hz0
      rw [hT] at hzT
      exact mem_filter.2 ⟨hzY, part_of_mem_cls hzT⟩
    obtain ⟨NU, hNU, -, -⟩ := h.hsize (q + 1) hlast.le (k * i + r) htl
    have hYsz : ((#(cls part (Pt (q + 2) t') j) : ℕ) : ℝ) ≤ u / k + 1 := by
      have e1 := h.hsz (q + 1) hlast (k * i + r) htl NU hNU (t' % k) (Nat.mod_lt _ hk0) j
      rw [← hpar, Nat.div_add_mod] at e1
      rw [e1]
      have huNU : u = NU := by rw [hu, hT, hNU j]
      have hle : ((NU / k : ℕ) : ℝ) ≤ u / k := by
        rw [huNU]
        exact Nat.cast_div_le
      rcases BKLOT.getD_eqSizes_mem (N := NU) hk0 (Nat.mod_lt t' hk0) with e2 | e2 <;> rw [e2] <;>
        push_cast <;> linarith
    have hURt : ((#(Pt (q + 1) (k * i + r)) : ℕ) : ℝ) ≤ #(Pt q i) := by
      exact_mod_cast card_le_card (h.hsub q hq i hi r hr)
    have hc' : (BKLOT.dg (R (q + 2)) y T₁ : ℝ) ≤
        ρ * BKLOT.dg (BKLOT.crossE Pt k (q + 2) G.edgeFinset) y T₁ + e := by
      rw [abs_le] at hc
      have : γ * #(Pt (q + 1) (k * i + r)) ≤ e := by
        rw [he]; exact mul_le_mul_of_nonneg_left hURt h.hγ0
      linarith
    have hsdR : (BKLOT.dg (BKLOT.crossE Pt k (q + 2) G.edgeFinset \ R (q + 2)) y T₁ : ℝ) +
        BKLOT.dg (R (q + 2)) y T₁ = BKLOT.dg (BKLOT.crossE Pt k (q + 2) G.edgeFinset) y T₁ := by
      exact_mod_cast hsd
    have hlossR : (BKLOT.dg G.edgeFinset y T₀ : ℝ) ≤
        BKLOT.dg (BKLOT.crossE Pt k (q + 2) G.edgeFinset) y T₀ +
          ((#(cls part (Pt (q + 2) t') j) : ℕ) : ℝ) := by
      have h1 : (BKLOT.dg G.edgeFinset y T₀ : ℝ) ≤
          BKLOT.dg (BKLOT.crossE Pt k (q + 2) G.edgeFinset) y T₀ +
            ((#(T₀ ∩ Pt (q + 2) t') : ℕ) : ℝ) := by exact_mod_cast hloss
      have h2 : ((#(T₀ ∩ Pt (q + 2) t') : ℕ) : ℝ) ≤ #(cls part (Pt (q + 2) t') j) := by
        exact_mod_cast hY
      linarith
    -- assemble
    obtain ⟨X, hX⟩ : ∃ X : ℝ,
        X = (BKLOT.dg (BKLOT.crossE Pt k (q + 2) G.edgeFinset) y T₀ : ℝ) := ⟨_, rfl⟩
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ,
        Z = (BKLOT.dg (BKLOT.crossE Pt k (q + 2) G.edgeFinset) y T₁ : ℝ) := ⟨_, rfl⟩
    rw [← hX] at hlossR hlv
    rw [← hZ] at hlv hc' hsdR
    have hZT : Z ≤ ((#T₁ : ℕ) : ℝ) := by
      rw [hZ]
      exact_mod_cast card_le_card (BKLOT.nbIn_subset _ _ _)
    have hXl : dx + dy - u - (u / k + 1) ≤ X := by linarith
    have hρX := mul_le_mul_of_nonneg_left hXl hρ0.le
    have hρZ := mul_le_mul_of_nonneg_left (hZT.trans hT₁c) hρ0.le
    have hρe : ρ * e ≤ e := by
      have := mul_le_mul_of_nonneg_right (show ρ ≤ 1 by linarith) he0
      linarith
    have hρρ : ρ * (ρ * dx) ≤ ρ ^ 2 * u := by
      have := mul_le_mul_of_nonneg_left hρdx hρ0.le
      nlinarith
    linarith
  · rw [if_neg hlast]
    unfold BKLOT.nextE at hlv
    rw [if_neg hlast, abs_le] at hlv
    have h1 := mul_le_mul_of_nonneg_left hyT₀ hρ0.le
    have h2 : 0 ≤ ρ * (u / k + 1) := by positivity
    have h3 : 0 ≤ ρ ^ 2 * u := by positivity
    have h4 : 0 ≤ α * u := by positivity
    linarith

end BKLOTGen.Vortex
