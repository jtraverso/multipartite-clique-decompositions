/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.DegFactsKr
public import BKLOT.DegSpecs
public import BKLOT.RoutingMain

/-!
# The family of degree transfer gadgets and the routing (Lemma 10.9 of BKLOT for `K_r`)

Fix for every class `j₁` a reference class `j0 j₁ ≠ j₁`. For all parts `a < b`, classes `j₁`,
`j₂ ∉ {j₁, j0 j₁}` and ordered rook edges `(x, z)` of the cell `P a ∩ V_{j₁}` there is one gadget
`θ(D_{x,z})` (`specsK`), used to move a unit of `d(·, P_b ∩ V_{j₂}) - d(·, P_b ∩ V_{j0 j₁})`
from `x` to `z`. A vertex is a root of at most `2 k r (2 (c/q) + q + 1)` gadgets.

For a graph `H`, the surplus of `v ∈ P_a ∩ V_{j₁}` is
`d_H(v, P_b ∩ V_{j₂}) - d_H(v, P_b ∩ V_{j0 j₁})` (or the opposite deficit); under (Q2) and (Q3) the
routing lemma (`BKLOT.exists_routing`, rook graph) gives the ordered rook edges along which to
transfer (`exists_routingsK`).
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen.Bal

variable {W : Type*} [Fintype W] [DecidableEq W] {s : ℕ}

/-- The reference class of `j₁`. -/
def j0 (j₁ : Fin (s + 2)) : Fin (s + 2) := if j₁ = 0 then 1 else 0

theorem j0_ne (j₁ : Fin (s + 2)) : j0 j₁ ≠ j₁ := by
  unfold j0
  split_ifs with h
  · rw [h]; exact Fin.ne_of_val_ne (by simp)
  · exact Ne.symm h

/-- The gadget tuples `(a, b, j₁, j₂, x, z)`. -/
abbrev Tup (W : Type*) (s : ℕ) := ℕ × ℕ × Fin (s + 2) × Fin (s + 2) × W × W

open Classical in
/-- The gadgets: parts `a < b`, classes `j₁`, `j₂ ∉ {j₁, j0 j₁}` and an ordered rook edge
`(x, z)` of `P a ∩ V_{j₁}`. -/
noncomputable def specsK (part : W → Fin (s + 2)) (P : ℕ → Finset W) (k q : ℕ) :
    Finset (Tup W s) :=
  (range k ×ˢ range k ×ˢ univ ×ˢ univ ×ˢ univ ×ˢ univ).filter fun t =>
    t.1 < t.2.1 ∧ t.2.2.2.1 ≠ t.2.2.1 ∧ t.2.2.2.1 ≠ j0 t.2.2.1 ∧
      rookAdj (Vortex.cls part (P t.1) t.2.2.1) q t.2.2.2.2.1 t.2.2.2.2.2

theorem mem_specsK {part : W → Fin (s + 2)} {P : ℕ → Finset W} {k q : ℕ} {t : Tup W s} :
    t ∈ specsK part P k q ↔ t.1 < t.2.1 ∧ t.2.1 < k ∧ t.2.2.2.1 ≠ t.2.2.1 ∧
      t.2.2.2.1 ≠ j0 t.2.2.1 ∧
      rookAdj (Vortex.cls part (P t.1) t.2.2.1) q t.2.2.2.2.1 t.2.2.2.2.2 := by
  classical
  simp only [specsK, mem_filter, mem_product, mem_range, mem_univ, and_true]
  constructor
  · rintro ⟨⟨-, h2⟩, h3, h4⟩; exact ⟨h3, h2, h4⟩
  · rintro ⟨h3, h2, h4⟩; exact ⟨⟨by omega, h2⟩, h3, h4⟩

/-- The number of gadgets with a given root, per part. -/
def rookDegK (k s cm q : ℕ) : ℕ := k * (s + 2) * (2 * (cm / q) + q + 1)

theorem rookAdj_symm {C : Finset W} {q : ℕ} {x z : W} (h : rookAdj C q x z) : rookAdj C q z x := by
  obtain ⟨hx, hz, hne, h | h⟩ := h
  · exact ⟨hz, hx, Ne.symm hne, Or.inl h.symm⟩
  · exact ⟨hz, hx, Ne.symm hne, Or.inr h.symm⟩

/-- The gadgets with a given root (first or second). -/
theorem card_specsK_root {part : W → Fin (s + 2)} {P : ℕ → Finset W} {k q cm : ℕ} (hq : 0 < q)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hcm : ∀ a < k, ∀ j : Fin (s + 2), #(Vortex.cls part (P a) j) ≤ cm) (w : W)
    (sel sel' : Tup W s → W) (hsel : ∀ t ∈ specsK part P k q,
      rookAdj (Vortex.cls part (P t.1) t.2.2.1) q (sel t) (sel' t))
    (hrec : ∀ t t' : Tup W s, t.1 = t'.1 → t.2.1 = t'.2.1 → t.2.2.1 = t'.2.2.1 →
      t.2.2.2.1 = t'.2.2.2.1 → sel t = sel t' → sel' t = sel' t' → t = t') :
    #((specsK part P k q).filter fun t => sel t = w) ≤ rookDegK k s cm q := by
  classical
  rcases ((specsK part P k q).filter fun t => sel t = w).eq_empty_or_nonempty with h | ⟨t₀, ht₀⟩
  · rw [h]; exact Nat.zero_le _
  obtain ⟨ht₀, hw₀⟩ := mem_filter.1 ht₀
  obtain ⟨h01, h0k, -, -, -⟩ := mem_specsK.1 ht₀
  have hw0C := hsel t₀ ht₀
  have hpart : ∀ t ∈ (specsK part P k q).filter (fun t => sel t = w),
      t.1 = t₀.1 ∧ t.2.2.1 = t₀.2.2.1 := by
    intro t ht
    obtain ⟨ht, hw⟩ := mem_filter.1 ht
    obtain ⟨h1, hk, -⟩ := mem_specsK.1 ht
    have hC' := (hsel t ht).1
    have hw0C' := hw0C.1
    rw [hw] at hC'
    rw [hw₀] at hw0C'
    refine ⟨?_, (Vortex.part_of_mem_cls hC').symm.trans (Vortex.part_of_mem_cls hw0C')⟩
    by_contra hne
    exact disjoint_left.1 (hdisjP t.1 (by omega) t₀.1 (by omega) hne)
      (Vortex.cls_subset _ _ _ hC') (Vortex.cls_subset _ _ _ hw0C')
  calc #((specsK part P k q).filter fun t => sel t = w)
      ≤ #(range k ×ˢ (univ : Finset (Fin (s + 2))) ×ˢ
          (univ.filter fun z => rookAdj (Vortex.cls part (P t₀.1) t₀.2.2.1) q w z)) := by
        refine card_le_card_of_injOn (fun t => (t.2.1, t.2.2.2.1, sel' t)) (fun t ht => ?_)
          (fun t ht t' ht' h => ?_)
        · have ht := mem_coe.1 ht
          obtain ⟨h1, h2⟩ := hpart t ht
          obtain ⟨ht', hw⟩ := mem_filter.1 ht
          obtain ⟨-, hk, -⟩ := mem_specsK.1 ht'
          have hadj := hsel t ht'
          rw [h1, h2, hw] at hadj
          exact mem_product.2 ⟨mem_range.2 hk, mem_product.2 ⟨mem_univ _,
            mem_filter.2 ⟨mem_univ _, hadj⟩⟩⟩
        · have ht := mem_coe.1 ht
          have ht' := mem_coe.1 ht'
          obtain ⟨h1, h2⟩ := hpart t ht
          obtain ⟨h1', h2'⟩ := hpart t' ht'
          have hw := (mem_filter.1 ht).2
          have hw' := (mem_filter.1 ht').2
          simp only [Prod.mk.injEq] at h
          exact hrec t t' (h1.trans h1'.symm) h.1 (h2.trans h2'.symm) h.2.1 (hw.trans hw'.symm)
            h.2.2
    _ ≤ rookDegK k s cm q := by
        rw [card_product, card_product, card_range, card_univ, Fintype.card_fin, rookDegK,
          Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (card_rook_nbrs hq w (hcm _ (by omega) _)))

theorem card_specsK_x {part : W → Fin (s + 2)} {P : ℕ → Finset W} {k q cm : ℕ} (hq : 0 < q)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hcm : ∀ a < k, ∀ j : Fin (s + 2), #(Vortex.cls part (P a) j) ≤ cm) (w : W) :
    #((specsK part P k q).filter fun t => t.2.2.2.2.1 = w) ≤ rookDegK k s cm q :=
  card_specsK_root hq hdisjP hcm w (fun t => t.2.2.2.2.1) (fun t => t.2.2.2.2.2)
    (fun t ht => (mem_specsK.1 ht).2.2.2.2)
    (fun t t' h1 h2 h3 h4 h5 h6 => Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4
      (Prod.ext h5 h6)))))

theorem card_specsK_z {part : W → Fin (s + 2)} {P : ℕ → Finset W} {k q cm : ℕ} (hq : 0 < q)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hcm : ∀ a < k, ∀ j : Fin (s + 2), #(Vortex.cls part (P a) j) ≤ cm) (w : W) :
    #((specsK part P k q).filter fun t => t.2.2.2.2.2 = w) ≤ rookDegK k s cm q :=
  card_specsK_root hq hdisjP hcm w (fun t => t.2.2.2.2.2) (fun t => t.2.2.2.2.1)
    (fun t ht => rookAdj_symm (mem_specsK.1 ht).2.2.2.2)
    (fun t t' h1 h2 h3 h4 h5 h6 => Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4
      (Prod.ext h6 h5)))))

/-- The number of gadgets. -/
theorem card_specsK {part : W → Fin (s + 2)} {P : ℕ → Finset W} {k q cm : ℕ} (hq : 0 < q)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hcm : ∀ a < k, ∀ j : Fin (s + 2), #(Vortex.cls part (P a) j) ≤ cm) :
    #(specsK part P k q) ≤ Fintype.card W * rookDegK k s cm q := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun t => t.2.2.2.2.1) (t := univ) fun _ _ => mem_univ _]
  calc ∑ w, #((specsK part P k q).filter fun t => t.2.2.2.2.1 = w)
      ≤ ∑ _w : W, rookDegK k s cm q := sum_le_sum fun w _ => card_specsK_x hq hdisjP hcm w
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]

/-! ### Enumeration -/

section Enum

variable {α : Type*} [DecidableEq α]

/-- The `i`-th element of a finite set. -/
noncomputable def tAt (T : Finset α) (t₀ : α) (i : ℕ) : α :=
  if h : i < #T then (T.equivFin.symm ⟨i, h⟩).val else t₀

/-- The index of an element. -/
noncomputable def tIdx (T : Finset α) (t : α) : ℕ :=
  if h : t ∈ T then (T.equivFin ⟨t, h⟩).val else 0

variable {T : Finset α} {t₀ : α}

theorem tAt_mem {i : ℕ} (hi : i < #T) : tAt T t₀ i ∈ T := by
  rw [tAt, dif_pos hi]
  exact (T.equivFin.symm ⟨i, hi⟩).property

theorem tIdx_lt {t : α} (ht : t ∈ T) : tIdx T t < #T := by
  rw [tIdx, dif_pos ht]
  exact (T.equivFin ⟨t, ht⟩).isLt

theorem tAt_tIdx {t : α} (ht : t ∈ T) : tAt T t₀ (tIdx T t) = t := by
  rw [tAt, dif_pos (tIdx_lt ht)]
  simp [tIdx, ht]

theorem tIdx_tAt {i : ℕ} (hi : i < #T) : tIdx T (tAt T t₀ i) = i := by
  rw [tIdx, dif_pos (tAt_mem hi)]
  simp [tAt, hi]

theorem tIdx_inj {t t' : α} (ht : t ∈ T) (ht' : t' ∈ T) (h : tIdx T t = tIdx T t') : t = t' := by
  rw [← tAt_tIdx (t₀ := t) ht, ← tAt_tIdx (t₀ := t) ht', h]

theorem card_filter_tAt (p : α → Prop) [DecidablePred p] :
    #((range #T).filter fun i => p (tAt T t₀ i)) = #(T.filter p) := by
  refine card_bij (fun i _ => tAt T t₀ i) (fun i hi => ?_) (fun i hi i' hi' h => ?_)
    (fun t ht => ?_)
  · obtain ⟨hi, hp⟩ := mem_filter.1 hi
    exact mem_filter.2 ⟨tAt_mem (mem_range.1 hi), hp⟩
  · rw [← tIdx_tAt (t₀ := t₀) (mem_range.1 (mem_filter.1 hi).1),
      ← tIdx_tAt (t₀ := t₀) (mem_range.1 (mem_filter.1 hi').1), h]
  · obtain ⟨ht, hp⟩ := mem_filter.1 ht
    exact ⟨tIdx T t, mem_filter.2 ⟨mem_range.2 (tIdx_lt ht), by rw [tAt_tIdx ht]; exact hp⟩,
      tAt_tIdx ht⟩

end Enum

/-! ### Routing -/

/-- The surplus of `v` for the parts `a, b` and the classes `j₁, j₂`. -/
def surK (part : W → Fin (s + 2)) (P : ℕ → Finset W) (H : Finset (Sym2 W)) (a b : ℕ)
    (j₁ j₂ : Fin (s + 2)) (v : W) : ℕ :=
  if v ∈ Vortex.cls part (P a) j₁ then
    dg H v (Vortex.cls part (P b) j₂) - dg H v (Vortex.cls part (P b) (j0 j₁)) else 0

/-- The deficit of `v` for the parts `a, b` and the classes `j₁, j₂`. -/
def dfcK (part : W → Fin (s + 2)) (P : ℕ → Finset W) (H : Finset (Sym2 W)) (a b : ℕ)
    (j₁ j₂ : Fin (s + 2)) (v : W) : ℕ :=
  if v ∈ Vortex.cls part (P a) j₁ then
    dg H v (Vortex.cls part (P b) (j0 j₁)) - dg H v (Vortex.cls part (P b) j₂) else 0

theorem surK_dfcK (part : W → Fin (s + 2)) (P : ℕ → Finset W) (H : Finset (Sym2 W)) (a b : ℕ)
    (j₁ j₂ : Fin (s + 2)) {v : W} (hv : v ∈ Vortex.cls part (P a) j₁) :
    dg H v (Vortex.cls part (P b) j₂) + dfcK part P H a b j₁ j₂ v =
      dg H v (Vortex.cls part (P b) (j0 j₁)) + surK part P H a b j₁ j₂ v := by
  simp only [surK, dfcK, if_pos hv]
  omega

/-- **Lemma 10.9, the transfers.** -/
theorem exists_routingsK (part : W → Fin (s + 2)) (P : ℕ → Finset W) {k q c₀ cm D θr : ℕ}
    (w₀ : W) (hq : 0 < q) (hθr : 0 < θr)
    (hc₀ : ∀ a < k, ∀ j : Fin (s + 2), c₀ ≤ #(Vortex.cls part (P a) j))
    (hcm : ∀ a < k, ∀ j : Fin (s + 2), #(Vortex.cls part (P a) j) ≤ cm)
    (hroomr : 2 * (θr + 3 + D * 3) + 2 * (cm * D) * 3 ^ 2 / θr + 3 < c₀ / q ^ 2 - 2)
    (H : Finset (Sym2 W))
    (hQ2 : ∀ a < k, ∀ b < k, a < b → ∀ j c c' : Fin (s + 2), c ≠ j → c' ≠ j →
      eAB H (Vortex.cls part (P a) j) (Vortex.cls part (P b) c) =
        eAB H (Vortex.cls part (P a) j) (Vortex.cls part (P b) c'))
    (hQ3 : ∀ a < k, ∀ b < k, a < b → ∀ v ∈ P a, ∀ c c' : Fin (s + 2), c ≠ part v →
      c' ≠ part v →
      dg H v (Vortex.cls part (P b) c) ≤ dg H v (Vortex.cls part (P b) c') + D) :
    ∃ E : ℕ → ℕ → Fin (s + 2) → Fin (s + 2) → Finset (W × W), ∀ a < k, ∀ b < k, a < b →
      ∀ j₁ j₂ : Fin (s + 2), j₂ ≠ j₁ →
      (∀ e ∈ E a b j₁ j₂, rookAdj (Vortex.cls part (P a) j₁) q e.1 e.2) ∧
      ∀ v, #((E a b j₁ j₂).filter fun e => e.1 = v) + dfcK part P H a b j₁ j₂ v =
        #((E a b j₁ j₂).filter fun e => e.2 = v) + surK part P H a b j₁ j₂ v := by
  classical
  have hE : ∀ (a b : ℕ) (j₁ j₂ : Fin (s + 2)), ∃ E : Finset (W × W), a < k → b < k → a < b →
      j₂ ≠ j₁ → (∀ e ∈ E, rookAdj (Vortex.cls part (P a) j₁) q e.1 e.2) ∧
      ∀ v, #(E.filter fun e => e.1 = v) + dfcK part P H a b j₁ j₂ v =
        #(E.filter fun e => e.2 = v) + surK part P H a b j₁ j₂ v := by
    intro a b j₁ j₂
    by_cases h : a < k ∧ b < k ∧ a < b ∧ j₂ ≠ j₁
    · obtain ⟨ha, hb, hab, hj⟩ := h
      set C := Vortex.cls part (P a) j₁ with hC
      have hpv : ∀ v ∈ C, part v = j₁ := fun v hv => Vortex.part_of_mem_cls hv
      have hsum : ∑ v ∈ C, surK part P H a b j₁ j₂ v = ∑ v ∈ C, dfcK part P H a b j₁ j₂ v := by
        have h1 := sum_congr rfl fun v hv => surK_dfcK part P H a b j₁ j₂ (v := v) hv
        rw [sum_add_distrib, sum_add_distrib, ← eAB_eq_sum, ← eAB_eq_sum,
          hQ2 a ha b hb hab j₁ j₂ (j0 j₁) hj (j0_ne j₁), ← hC] at h1
        omega
      have hF : ∀ v, surK part P H a b j₁ j₂ v + dfcK part P H a b j₁ j₂ v ≤ D := by
        intro v
        by_cases hv : v ∈ C
        · have hvP : v ∈ P a := Vortex.cls_subset _ _ _ hv
          have h1 := hQ3 a ha b hb hab v hvP j₂ (j0 j₁) (by rw [hpv v hv]; exact hj)
            (by rw [hpv v hv]; exact j0_ne j₁)
          have h2 := hQ3 a ha b hb hab v hvP (j0 j₁) j₂ (by rw [hpv v hv]; exact j0_ne j₁)
            (by rw [hpv v hv]; exact hj)
          simp only [surK, dfcK, ← hC, if_pos hv]
          omega
        · simp [surK, dfcK, ← hC, hv]
      have hsur_le : ∑ v ∈ C, surK part P H a b j₁ j₂ v ≤ cm * D := by
        calc ∑ v ∈ C, surK part P H a b j₁ j₂ v ≤ ∑ _v ∈ C, D :=
              sum_le_sum fun v _ => (Nat.le_add_right _ _).trans (hF v)
          _ = #C * D := by rw [sum_const, smul_eq_mul]
          _ ≤ cm * D := Nat.mul_le_mul_right _ (hcm a ha j₁)
      have hroom : 2 * (θr + 3 + D * 3) + 2 * (∑ v ∈ C, surK part P H a b j₁ j₂ v) * 3 ^ 2 / θr +
          3 < #C / q ^ 2 - 2 := by
        have h1 : 2 * (∑ v ∈ C, surK part P H a b j₁ j₂ v) * 3 ^ 2 / θr ≤
            2 * (cm * D) * 3 ^ 2 / θr :=
          Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsur_le))
        have h2 : c₀ / q ^ 2 ≤ #C / q ^ 2 := Nat.div_le_div_right (hc₀ a ha j₁)
        omega
      obtain ⟨E, hE1, hE2⟩ := exists_routing C hq (surK part P H a b j₁ j₂)
        (dfcK part P H a b j₁ j₂) w₀
        (fun v hv => by
          by_contra hn
          simp [surK, ← hC, hn] at hv)
        (fun v hv => by
          by_contra hn
          simp [dfcK, ← hC, hn] at hv)
        (fun v => by
          by_cases hv : v ∈ C
          · simp only [surK, dfcK, ← hC, if_pos hv]; omega
          · simp [surK, dfcK, ← hC, hv])
        hsum hθr hF hroom
      exact ⟨E, fun _ _ _ _ => ⟨fun e he => by
        obtain ⟨h1, h2, h3, h4⟩ := hE1 e he
        exact ⟨h1, h2, h3, h4⟩, hE2⟩⟩
    · exact ⟨∅, fun ha hb hab hj => absurd ⟨ha, hb, hab, hj⟩ h⟩
  choose E hE using hE
  exact ⟨E, fun a ha b hb hab j₁ j₂ hj => hE a b j₁ j₂ ha hb hab hj⟩

end BKLOTGen.Bal
