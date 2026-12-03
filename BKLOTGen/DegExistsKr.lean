/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.DegSpecsKr

/-!
# A degree balancing graph for `K_r` (Propositions 10.10 and 10.11 of BKLOT)

Embed one copy of `θ(D_{x,z})` for every gadget of `specsK` (all pairs of parts `a < b`, classes
`j₁`, `j₂ ∉ {j₁, j0 j₁}` and ordered rook edges `(x, z)` of the cells), and complete the copies
to units with absorbers for the whole copy and for `D₁ - D₂` (`exists_unitsK`). The union `B` of
the units decomposes into copies of `K_r`, is locally balanced (Proposition 10.8(ii)) and has
bounded maximum degree. Given a graph `H` satisfying (Q2) and (Q3), route the imbalances
`d_H(v, U^b_{j₂}) - d_H(v, U^b_{j0 j₁})` of every cell (Lemma 10.9) and add the parts `D₂` of the
gadgets along the routes: by Proposition 10.8(iii) every vertex of a part `a` then has the same
degree into all the cells of a later part `b` of the classes other than its own, and `B` minus
the added parts still decomposes.
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen.Bal

variable {W : Type*} [Fintype W] [DecidableEq W] {s : ℕ}

open ThK

/-- **Proposition 10.6, the decomposition**, for any set `U` of used units. -/
theorem hasKDecomp_sdiff_units' {r ℓ : ℕ} (U : Finset ℕ) (hU : U ⊆ range ℓ)
    (Q Y : ℕ → Finset (Sym2 W))
    (hQd : ∀ t < ℓ, ∀ t' < ℓ, t ≠ t' → Disjoint (Q t) (Q t'))
    (hYQ : ∀ t ∈ U, Y t ⊆ Q t)
    (hQ : ∀ t < ℓ, HasKDecomp r (Q t)) (hQY : ∀ t ∈ U, HasKDecomp r (Q t \ Y t)) :
    U.biUnion Y ⊆ (range ℓ).biUnion Q ∧
      HasKDecomp r ((range ℓ).biUnion Q \ U.biUnion Y) := by
  classical
  refine ⟨fun z hz => ?_, ?_⟩
  · obtain ⟨t, ht, hz⟩ := mem_biUnion.1 hz
    exact mem_biUnion.2 ⟨t, hU ht, hYQ t ht hz⟩
  have hset : (range ℓ).biUnion Q \ U.biUnion Y =
      (range ℓ).biUnion fun t => if t ∈ U then Q t \ Y t else Q t := by
    ext z
    simp only [mem_sdiff, mem_biUnion, mem_range, not_exists, not_and]
    constructor
    · rintro ⟨⟨t, ht, hz⟩, hY⟩
      refine ⟨t, ht, ?_⟩
      split_ifs with h
      · exact mem_sdiff.2 ⟨hz, hY t h⟩
      · exact hz
    · rintro ⟨t, ht, hz⟩
      have hzQ : z ∈ Q t := by
        split_ifs at hz
        · exact (mem_sdiff.1 hz).1
        · exact hz
      refine ⟨⟨t, ht, hzQ⟩, fun t' ht' hzY => ?_⟩
      have ht'ℓ := mem_range.1 (hU ht')
      have htt : t' = t := by
        by_contra hne
        exact disjoint_left.1 (hQd t' ht'ℓ t ht hne) (hYQ t' ht' hzY) hzQ
      subst htt
      rw [if_pos ht'] at hz
      exact (mem_sdiff.1 hz).2 hzY
  rw [hset]
  refine HasKDecomp.biUnion (fun t ht => ?_) (fun t ht t' ht' hne => ?_)
  · have ht := mem_range.1 ht
    split_ifs with h
    · exact hQY t h
    · exact hQ t ht
  · have ht := mem_range.1 (mem_coe.1 ht)
    have ht' := mem_range.1 (mem_coe.1 ht')
    have hsub : ∀ u, (if u ∈ U then Q u \ Y u else Q u) ⊆ Q u := fun u => by
      split_ifs
      · exact sdiff_subset
      · exact le_rfl
    exact (hQd t ht t' ht' hne).mono (hsub t) (hsub t')

theorem card_vset_image_Th {k : ℕ} (S : Finset ((KV k s × KV k s) × ℕ)) (f : ℕ → W) :
    #(vset ((Th S).image (Sym2.map f))) ≤ #(supp (Th S)) := by
  refine (card_le_card (t := (supp (Th S)).image f) fun x hx => ?_).trans card_image_le
  obtain ⟨e, he, hxe⟩ := mem_vset.1 hx
  obtain ⟨e', he', rfl⟩ := mem_image.1 he
  obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.1 hxe
  exact mem_image.2 ⟨y, mem_supp.2 ⟨e', he', hy⟩, rfl⟩

theorem card_univ_eqK (part : W → Fin (s + 2)) {n : ℕ}
    (hpart : ∀ i, #(univ.filter fun w => part w = i) = n) : Fintype.card W = (s + 2) * n := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := part) (t := univ) fun _ _ => mem_univ _]
  simp [hpart]

/-- The maximum degree of the copies of `θ(D)`. -/
def Δ₃K (k s cm q θ₁ : ℕ) : ℕ := θ₁ + BDK s + 2 * rookDegK k s cm q * BDK s

/-- The absorber size bound for `θ(D)`. -/
def ADK (s : ℕ) : ℕ := absBoundK (s + 1) (BDK s) (BDK s ^ 2) (BDK s ^ 2)

/-- The maximum degree of the degree balancing graph. -/
def ΔdK (k s cm q θ₁ θ₂ : ℕ) : ℕ :=
  Δ₃K k s cm q θ₁ + (θ₂ + ADK s + 2 * Δ₃K k s cm q θ₁ * ADK s)

/-- **Propositions 10.10 and 10.11 for `K_r`**: a degree balancing graph. -/
theorem exists_degree_balancingK (hs : 1 ≤ s) (G : SimpleGraph W) [DecidableRel G.Adj]
    (part : W → Fin (s + 2)) (P : ℕ → Finset W) {k n q θ₁ θ₂ θr σ c₀ cm D : ℕ} (w₀ : W)
    (hG3 : ∀ x y, G.Adj x y → part x ≠ part y)
    (hpart : ∀ i, #(univ.filter fun w => part w = i) = n)
    (hcover : ∀ j : Fin (s + 2), Vortex.cls part univ j =
      (range k).biUnion fun i => Vortex.cls part (P i) j)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hσ : ∀ x (a : ℕ), a < k → ∀ j : Fin (s + 2), part x ≠ j →
      #((Vortex.cls part (P a) j).filter fun w => ¬ G.Adj x w) ≤ σ)
    (hc₀ : ∀ a < k, ∀ j : Fin (s + 2), c₀ ≤ #(Vortex.cls part (P a) j))
    (hcm : ∀ a < k, ∀ j : Fin (s + 2), #(Vortex.cls part (P a) j) ≤ cm)
    (hq : 0 < q) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hθr : 0 < θr)
    (hroom₁ : (s + 1) * Δ₃K k s cm q θ₁ +
        2 * ((s + 2) * n * rookDegK k s cm q) * BDK s ^ 2 / θ₁ + BDK s <
      c₀ - (s + 1) * (σ + 1))
    (hroom₂ : 2 * (s + 1) * (θ₂ + ADK s + 2 * Δ₃K k s cm q θ₁ * ADK s) +
      2 * ((s + 2) * n * rookDegK k s cm q * 2) * ADK s ^ 2 / θ₂ + ADK s <
      n - 2 * (s + 1) * (k * σ + cm + Δ₃K k s cm q θ₁) - 2 * (s + 1) - BDK s)
    (hroomr : 2 * (θr + 3 + D * 3) + 2 * (cm * D) * 3 ^ 2 / θr + 3 < c₀ / q ^ 2 - 2) :
    ∃ B : Finset (Sym2 W), B ⊆ G.edgeFinset ∧ HasKDecomp (s + 2) B ∧
      (∀ x, edeg B x ≤ ΔdK k s cm q θ₁ θ₂) ∧
      (∀ i < k, ∀ x ∈ P i, ∀ j j', j ≠ part x → j' ≠ part x →
        dg B x (Vortex.cls part (P i) j) = dg B x (Vortex.cls part (P i) j')) ∧
      ∀ H : Finset (Sym2 W), Disjoint H B →
        (∀ a < k, ∀ b < k, a < b → ∀ j c c' : Fin (s + 2), c ≠ j → c' ≠ j →
          eAB H (Vortex.cls part (P a) j) (Vortex.cls part (P b) c) =
            eAB H (Vortex.cls part (P a) j) (Vortex.cls part (P b) c')) →
        (∀ a < k, ∀ b < k, a < b → ∀ v ∈ P a, ∀ c c' : Fin (s + 2), c ≠ part v →
          c' ≠ part v →
          dg H v (Vortex.cls part (P b) c) ≤ dg H v (Vortex.cls part (P b) c') + D) →
        ∃ B' ⊆ B, HasKDecomp (s + 2) (B \ B') ∧
          ∀ a < k, ∀ b < k, a < b → ∀ v ∈ P a, ∀ c c' : Fin (s + 2), c ≠ part v →
            c' ≠ part v →
            dg (H ∪ B') v (Vortex.cls part (P b) c) = dg (H ∪ B') v (Vortex.cls part (P b) c') := by
  classical
  unfold Δ₃K at hroom₁
  set rd := rookDegK k s cm q with hrd
  set T := specsK part P k q with hT
  set m := #T with hm
  have hmn : m ≤ (s + 2) * n * rd := by
    have := card_specsK (part := part) (P := P) hq hdisjP hcm
    rwa [card_univ_eqK part hpart] at this
  set t₀ : Tup W s := (0, 0, 0, 0, w₀, w₀)
  set d : ℕ → DSpecK W s := fun i =>
    ⟨(tAt T t₀ i).1, (tAt T t₀ i).2.1, (tAt T t₀ i).2.2.1, (tAt T t₀ i).2.2.2.1,
      (tAt T t₀ i).2.2.2.2.1, (tAt T t₀ i).2.2.2.2.2⟩ with hd
  have hspec : ∀ i < m, (d i).a < (d i).b ∧ (d i).b < k ∧ (d i).j₂ ≠ (d i).j₁ ∧
      (d i).j₂ ≠ j0 (d i).j₁ ∧
      rookAdj (Vortex.cls part (P (d i).a) (d i).j₁) q (d i).x (d i).y := fun i hi =>
    mem_specsK.1 (tAt_mem hi)
  -- the root counts
  have hρ : ∀ w, #((range m).filter fun i => w = (d i).x ∨ w = (d i).y) ≤ 2 * rd := by
    intro w
    show #((range m).filter fun i => w = (tAt T t₀ i).2.2.2.2.1 ∨
      w = (tAt T t₀ i).2.2.2.2.2) ≤ _
    have hc := card_filter_tAt (T := T) (t₀ := t₀)
      (fun t : Tup W s => w = t.2.2.2.2.1 ∨ w = t.2.2.2.2.2)
    rw [← hm] at hc
    rw [hc, filter_or]
    refine (card_union_le _ _).trans ?_
    have h1 : #(T.filter fun t => t.2.2.2.2.1 = w) ≤ rd :=
      card_specsK_x (part := part) (P := P) hq hdisjP hcm w
    have h2 : #(T.filter fun t => t.2.2.2.2.2 = w) ≤ rd :=
      card_specsK_z (part := part) (P := P) hq hdisjP hcm w
    simp only [eq_comm (a := w)]
    omega
  -- the copies of `θ(D)`
  obtain ⟨f, hEmb, hroots, hfG, hfd, hfdeg⟩ := exists_D_copiesK G part P (S := S₁) ord_S₁.ok
    card_supp_S₁ (m := m) (θ := θ₁) (ρ := 2 * rd) (σ := σ) (c₀ := c₀) hθ₁ d
    (fun i hi => (hspec i hi).2.2.2.2.2.2.1)
    (fun i hi => (hspec i hi).2.2.2.2.1) (fun i hi => (hspec i hi).2.2.2.2.2.1) hρ
    (fun i hi x c j hc hx => by
      have := hspec i hi
      rcases hc with rfl | rfl
      · exact hσ x _ (by omega) j hx
      · exact hσ x _ this.2.1 j hx)
    (fun i hi c j hc => by
      have := hspec i hi
      rcases hc with rfl | rfl
      · exact hc₀ _ (by omega) j
      · exact hc₀ _ this.2.1 j) (by
      have : 2 * m * BDK s ^ 2 / θ₁ ≤ 2 * ((s + 2) * n * rd) * BDK s ^ 2 / θ₁ :=
        Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmn))
      omega)
  set D₁ : ℕ → Finset (Sym2 W) := fun i => (Th S₁).image (Sym2.map (f i)) with hD₁
  set D₂ : ℕ → Finset (Sym2 W) := fun i =>
    (Th (S₂ (d i).j₁ (d i).j₂)).image (Sym2.map (f i)) with hD₂
  set D₁₂ : ℕ → Finset (Sym2 W) := fun i =>
    (Th (bl (dMGK (d i).j₁ (d i).j₂) oneMGK)).image (Sym2.map (f i)) with hD₁₂
  have hsplit : ∀ i < m, D₁ i = D₂ i ∪ D₁₂ i ∧ Disjoint (D₂ i) (D₁₂ i) := by
    intro i hi
    refine ⟨?_, ?_⟩
    · simp only [hD₁, hD₂, hD₁₂]
      rw [← image_union, ← Th_union, ← S₁_eq]
    · exact disjoint_image_of_injOn (hEmb i hi).inj (Th_mono (S₂_sub _ _))
        (Th_mono (bl_mono (fun _ => Nat.zero_le _) le_rfl)) (Th_disjoint (S₂_disjoint _ _))
  have hD₂₁ : ∀ i < m, D₂ i ⊆ D₁ i := fun i hi => (hsplit i hi).1 ▸ subset_union_left
  have hD₁₂₁ : ∀ i < m, D₁₂ i ⊆ D₁ i := fun i hi => (hsplit i hi).1 ▸ subset_union_right
  -- the units
  have hσK : ∀ x (v : KV k s), part x ≠ v.2 →
      #((cellK part P v).filter fun w => ¬ G.Adj x w) ≤ σ := fun x v hv => hσ x v.1 v.1.isLt v.2 hv
  have hcmK : ∀ v : KV k s, #(cellK part P v) ≤ cm := fun v => hcm v.1 v.1.isLt v.2
  obtain ⟨Q, hJQ, hQG, hQd, hQdec, hQsep, hQdeg⟩ := exists_unitsK hs G part P (k := k) (n := n)
    (ℓ := m) (M := 2) (σ := σ) (cm := cm) (Δ := Δ₃K k s cm q θ₁) (Bv := BDK s) (θ := θ₂) w₀
    hG3 hpart hcover hdisjP hσK hcmK D₁ hfG hfd (fun x => by unfold Δ₃K; exact hfdeg x)
    (fun i t => if t = 0 then D₁ i else D₁₂ i)
    (by norm_num) (fun t => if_pos rfl)
    (fun t ht u hu => by
      split_ifs
      · exact le_rfl
      · exact hD₁₂₁ t ht)
    (fun t ht u hu => by
      split_ifs
      · exact (card_vset_image_Th _ _).trans card_supp_S₁
      · exact (card_vset_image_Th _ _).trans
          ((card_le_card (supp_mono (Th_mono (bl_mono (fun _ => Nat.zero_le _) le_rfl)))).trans
            card_supp_S₁))
    (fun t ht u hu x j j' hj hj' => by
      split_ifs
      · exact dg_J_cls ord_S₁ (hEmb t ht) le_rfl divisible_S₁ x j j' hj hj'
      · exact dg_J_cls ord_S₁ (hEmb t ht) (bl_mono (fun _ => Nat.zero_le _) le_rfl)
          (divisible_S₁₂ (Ne.symm (hspec t ht).2.2.1)) x j j' hj hj')
    hθ₂ (by
      have : 2 * (m * 2) * ADK s ^ 2 / θ₂ ≤
          2 * ((s + 2) * n * rd * 2) * ADK s ^ 2 / θ₂ :=
        Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ hmn)))
      unfold ADK at this hroom₂
      omega)
  have hQdec0 : ∀ t < m, HasKDecomp (s + 2) (Q t) := fun t ht => by
    have := hQdec t ht 0 (by norm_num) ∅ (empty_subset _) (by simp)
    rwa [sdiff_empty] at this
  have hpdQ : ((range m : Finset ℕ) : Set ℕ).PairwiseDisjoint Q := fun t ht t' ht' hne =>
    hQd t (mem_range.1 (mem_coe.1 ht)) t' (mem_range.1 (mem_coe.1 ht')) hne
  refine ⟨(range m).biUnion Q, fun e he => ?_, HasKDecomp.biUnion (fun t ht => hQdec0 t
    (mem_range.1 ht)) hpdQ, fun x => (hQdeg x).trans (by unfold ΔdK ADK; exact le_rfl), ?_, ?_⟩
  · obtain ⟨t, ht, he⟩ := mem_biUnion.1 he
    exact hQG t (mem_range.1 ht) he
  · -- local balance
    intro i hi x hx j j' hj hj'
    have hQJ : ∀ t < m, ∀ jj, dg (Q t) x (Vortex.cls part (P i) jj) =
        dg (D₁ t) x (Vortex.cls part (P i) jj) := by
      intro t ht jj
      have hQs : Q t = D₁ t ∪ (Q t \ D₁ t) := (union_sdiff_of_subset (hJQ t ht)).symm
      rw [hQs, dg_union disjoint_sdiff]
      have h0 : dg (Q t \ D₁ t) x (Vortex.cls part (P i) jj) = 0 := by
        refine card_eq_zero.2 (eq_empty_of_forall_notMem fun y hy => ?_)
        obtain ⟨hyT, hxy⟩ := mem_nbIn.1 hy
        obtain ⟨hxyQ, hxyJ⟩ := mem_sdiff.1 hxy
        exact hQsep t ht x y hxyQ hxyJ ⟨i, hi, hx, Vortex.cls_subset _ _ _ hyT⟩
      rw [h0, Nat.add_zero]
    rw [dg_biUnion hpdQ, dg_biUnion hpdQ]
    refine sum_congr rfl fun t ht => ?_
    have ht := mem_range.1 ht
    rw [hQJ t ht, hQJ t ht]
    obtain ⟨hab, hbk, -⟩ := hspec t ht
    have hdab : Disjoint (P (d t).a) (P (d t).b) := hdisjP _ (by omega) _ hbk (by omega)
    by_cases hi' : i = (d t).a ∨ i = (d t).b
    · exact dg_D₁_localK hdab ord_S₁ (fun w u hwu => by
        show (mult (bl 0 oneMGK)).val w u = 1
        rw [mult_zero_sub]
        exact val_oneMGK w u hwu) (hEmb t ht) hi' x hx j j' hj hj'
    · push Not at hi'
      have hxa : x ∉ P (d t).a := fun h =>
        disjoint_left.1 (hdisjP i hi _ (by omega) hi'.1) hx h
      have hxb : x ∉ P (d t).b := fun h =>
        disjoint_left.1 (hdisjP i hi _ hbk hi'.2) hx h
      rw [dg_D_zeroK (hEmb t ht) le_rfl x _ (Or.inl ⟨hxa, hxb⟩),
        dg_D_zeroK (hEmb t ht) le_rfl x _ (Or.inl ⟨hxa, hxb⟩)]
  · -- the balancing property
    intro H hHB hQ2 hQ3
    obtain ⟨E, hE⟩ := exists_routingsK part P w₀ hq hθr hc₀ hcm hroomr H hQ2 hQ3
    set ABJ : Finset (ℕ × ℕ × Fin (s + 2) × Fin (s + 2)) :=
      (range k ×ˢ range k ×ˢ (univ : Finset (Fin (s + 2))) ×ˢ (univ : Finset (Fin (s + 2)))).filter
        fun p => p.1 < p.2.1 ∧ p.2.2.2 ≠ p.2.2.1 ∧ p.2.2.2 ≠ j0 p.2.2.1 with hABJ
    set Euse : Finset (Tup W s) := ABJ.biUnion fun p =>
      (E p.1 p.2.1 p.2.2.1 p.2.2.2).image fun e => (p.1, p.2.1, p.2.2.1, p.2.2.2, e.1, e.2)
      with hEuse
    have hmemE : ∀ t ∈ Euse, ∃ p ∈ ABJ, ∃ e ∈ E p.1 p.2.1 p.2.2.1 p.2.2.2,
        t = (p.1, p.2.1, p.2.2.1, p.2.2.2, e.1, e.2) := by
      intro t ht
      obtain ⟨p, hp, ht⟩ := mem_biUnion.1 ht
      obtain ⟨e, he, rfl⟩ := mem_image.1 ht
      exact ⟨p, hp, e, he, rfl⟩
    have hABJ' : ∀ p ∈ ABJ, p.1 < k ∧ p.2.1 < k ∧ p.1 < p.2.1 ∧ p.2.2.2 ≠ p.2.2.1 ∧
        p.2.2.2 ≠ j0 p.2.2.1 := by
      intro p hp
      obtain ⟨hpm, hpab⟩ := mem_filter.1 hp
      simp only [mem_product, mem_range] at hpm
      exact ⟨hpm.1, hpm.2.1, hpab⟩
    have hEuseT : Euse ⊆ T := by
      intro t ht
      obtain ⟨p, hp, e, he, rfl⟩ := hmemE t ht
      obtain ⟨h1, h2, h3, h4, h5⟩ := hABJ' p hp
      exact mem_specsK.2 ⟨h3, h2, h4, h5, (hE p.1 h1 p.2.1 h2 h3 p.2.2.1 p.2.2.2 h4).1 e he⟩
    set U := Euse.image (tIdx T) with hU
    have hUm : U ⊆ range m := fun i hi => by
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hi
      exact mem_range.2 (tIdx_lt (hEuseT ht))
    obtain ⟨hsub, hdec⟩ := hasKDecomp_sdiff_units' U hUm Q D₂ hQd
      (fun t ht => (hD₂₁ t (mem_range.1 (hUm ht))).trans (hJQ t (mem_range.1 (hUm ht))))
      hQdec0 (fun t ht => by
        have ht' := mem_range.1 (hUm ht)
        refine hQdec t ht' 1 (by norm_num) (D₂ t) (hD₂₁ t ht') ?_
        show D₁ t \ D₂ t = D₁₂ t
        rw [(hsplit t ht').1, union_sdiff_left, sdiff_eq_self_of_disjoint (hsplit t ht').2.symm])
    refine ⟨U.biUnion D₂, hsub, hdec, ?_⟩
    intro a ha b hb hab v hv
    set j₀ := part v with hj₀
    have hvC : v ∈ Vortex.cls part (P a) j₀ := mem_filter.2 ⟨hv, rfl⟩
    have hdabP : Disjoint (P a) (P b) := hdisjP a ha b hb (by omega)
    have hpdU : (U : Set ℕ).PairwiseDisjoint D₂ := fun i hi i' hi' hne =>
      (hQd i (mem_range.1 (hUm hi)) i' (mem_range.1 (hUm hi')) hne).mono
        ((hD₂₁ i (mem_range.1 (hUm hi))).trans (hJQ i (mem_range.1 (hUm hi))))
        ((hD₂₁ i' (mem_range.1 (hUm hi'))).trans (hJQ i' (mem_range.1 (hUm hi'))))
    have hHB' : Disjoint H (U.biUnion D₂) := hHB.mono_right hsub
    have hdeg : ∀ cc : Fin (s + 2), dg (H ∪ U.biUnion D₂) v (Vortex.cls part (P b) cc) =
        dg H v (Vortex.cls part (P b) cc) +
          ∑ t ∈ Euse, dg (D₂ (tIdx T t)) v (Vortex.cls part (P b) cc) := by
      intro cc
      rw [dg_union hHB', dg_biUnion hpdU, hU,
        sum_image fun t ht t' ht' h => tIdx_inj (hEuseT ht) (hEuseT ht') h]
    -- the data of a used gadget
    have hdat : ∀ t ∈ Euse, tIdx T t < m ∧ d (tIdx T t) =
        ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩ := by
      intro t ht
      refine ⟨tIdx_lt (hEuseT ht), ?_⟩
      simp only [hd, tAt_tIdx (hEuseT ht)]
    -- the transfer of every used gadget, against the reference class
    have heq : ∀ c : Fin (s + 2), c ≠ j₀ → ∀ t ∈ Euse,
        dg (D₂ (tIdx T t)) v (Vortex.cls part (P b) c) +
          (if t.1 = a ∧ t.2.1 = b ∧ v = t.2.2.2.2.1 ∧ c = t.2.2.2.1 then 1 else 0) =
        dg (D₂ (tIdx T t)) v (Vortex.cls part (P b) (j0 j₀)) +
          (if t.1 = a ∧ t.2.1 = b ∧ v = t.2.2.2.2.2 ∧ c = t.2.2.2.1 then 1 else 0) := by
      intro c hc t ht
      obtain ⟨him, hdi⟩ := hdat t ht
      set i := tIdx T t with hi
      have ha' : (d i).a = t.1 := by rw [hdi]
      have hb' : (d i).b = t.2.1 := by rw [hdi]
      have hx' : (d i).x = t.2.2.2.2.1 := by rw [hdi]
      have hy' : (d i).y = t.2.2.2.2.2 := by rw [hdi]
      have hj1 : (d i).j₁ = t.2.2.1 := by rw [hdi]
      have hj2 : (d i).j₂ = t.2.2.2.1 := by rw [hdi]
      obtain ⟨hab₁, hbk₁, h21, h20, hrook⟩ := hspec i him
      rw [ha', hb'] at hab₁
      rw [hb'] at hbk₁
      by_cases hab' : t.1 = a ∧ t.2.1 = b
      · have hf := hEmb i him
        rw [ha', hb', hab'.1, hab'.2] at hf
        have key := dg_D₂K hdabP (Ne.symm h21) hf (S₂_sub (d i).j₁ (d i).j₂) v hv c (j0 j₀) hc
          (j0_ne j₀)
        rw [(hroots i him).1, (hroots i him).2, hx', hy'] at key
        -- the roots have the class of `j₁`, so the reference class is never moved
        have hx0 : ¬ (v = t.2.2.2.2.1 ∧ j0 j₀ = (d i).j₂) := by
          rintro ⟨hvx, h0⟩
          have hxC := hrook.1
          rw [hx', ha', hab'.1, ← hvx] at hxC
          have : j₀ = (d i).j₁ := by rw [hj₀]; exact Vortex.part_of_mem_cls hxC
          exact h20 (h0.symm.trans (by rw [this]))
        have hy0 : ¬ (v = t.2.2.2.2.2 ∧ j0 j₀ = (d i).j₂) := by
          rintro ⟨hvy, h0⟩
          have hyC := hrook.2.1
          rw [hy', ha', hab'.1, ← hvy] at hyC
          have : j₀ = (d i).j₁ := by rw [hj₀]; exact Vortex.part_of_mem_cls hyC
          exact h20 (h0.symm.trans (by rw [this]))
        rw [if_neg hx0, if_neg hy0] at key
        simp only [hab'.1, hab'.2, true_and]
        rw [← hj2]
        omega
      · have hzero : ∀ cc, dg (D₂ i) v (Vortex.cls part (P b) cc) = 0 := by
          intro cc
          refine dg_D_zeroK (hEmb i him) (S₂_sub _ _) v _ ?_
          rw [ha', hb']
          by_cases hb1 : b = t.2.1
          · have ha1 : t.1 ≠ a := fun h => hab' ⟨h, hb1.symm⟩
            refine Or.inl ⟨fun h => ?_, fun h => ?_⟩
            · exact disjoint_left.1 (hdisjP a ha t.1 (by omega) (Ne.symm ha1)) hv h
            · rw [← hb1] at h
              exact disjoint_left.1 hdabP hv h
          · by_cases hb2 : b = t.1
            · refine Or.inl ⟨fun h => ?_, fun h => ?_⟩
              · rw [← hb2] at h
                exact disjoint_left.1 hdabP hv h
              · exact disjoint_left.1 (hdisjP a ha t.2.1 hbk₁ (by omega)) hv h
            · refine Or.inr fun y hy => ⟨fun h => ?_, fun h => ?_⟩
              · exact disjoint_left.1 (hdisjP b hb t.1 (by omega) hb2)
                  (Vortex.cls_subset _ _ _ hy) h
              · exact disjoint_left.1 (hdisjP b hb t.2.1 hbk₁ hb1)
                  (Vortex.cls_subset _ _ _ hy) h
        rw [hzero c, hzero (j0 j₀), if_neg fun h => hab' ⟨h.1, h.2.1⟩,
          if_neg fun h => hab' ⟨h.1, h.2.1⟩]
    -- the root counts along the routes
    have hcnt : ∀ (sel : Tup W s → W) (sel' : W × W → W),
        (∀ (p : ℕ × ℕ × Fin (s + 2) × Fin (s + 2)) (e : W × W),
          sel (p.1, p.2.1, p.2.2.1, p.2.2.2, e.1, e.2) = sel' e) →
        (∀ p ∈ ABJ, ∀ e ∈ E p.1 p.2.1 p.2.2.1 p.2.2.2, sel' e ∈ Vortex.cls part (P p.1) p.2.2.1) →
        ∀ c : Fin (s + 2), c ≠ j₀ → c ≠ j0 j₀ → ∑ t ∈ Euse,
          (if t.1 = a ∧ t.2.1 = b ∧ v = sel t ∧ c = t.2.2.2.1 then 1 else 0) =
            #((E a b j₀ c).filter fun e => sel' e = v) := by
      intro sel sel' hsel hselC c hc hc0
      rw [sum_boole]
      symm
      refine card_bij (fun e _ => (a, b, j₀, c, e.1, e.2)) (fun e he => ?_)
        (fun e he e' he' h => ?_) (fun t ht => ?_)
      · obtain ⟨he, hev⟩ := mem_filter.1 he
        refine mem_filter.2 ⟨mem_biUnion.2 ⟨(a, b, j₀, c), mem_filter.2 ⟨?_, hab, hc, hc0⟩,
          mem_image.2 ⟨e, he, rfl⟩⟩, rfl, rfl, ?_, rfl⟩
        · simp [ha, hb]
        · rw [hsel (a, b, j₀, c) e, hev]
      · simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2.2.2.2.1 h.2.2.2.2.2
      · obtain ⟨ht, h1, h2, h3, h4⟩ := mem_filter.1 ht
        obtain ⟨p, hp, e, he, rfl⟩ := hmemE t ht
        simp only at h1 h2 h3 h4
        rw [hsel p e] at h3
        have hC := hselC p hp e he
        have hpj : p.2.2.1 = j₀ := by
          rw [hj₀, h3]; exact (Vortex.part_of_mem_cls hC).symm
        refine ⟨e, mem_filter.2 ⟨?_, h3.symm⟩, ?_⟩
        · rw [← h1, ← h2, ← hpj, h4]; exact he
        · rw [h1, h2, hpj, h4]
    have hselx : ∀ p ∈ ABJ, ∀ e ∈ E p.1 p.2.1 p.2.2.1 p.2.2.2,
        e.1 ∈ Vortex.cls part (P p.1) p.2.2.1 := fun p hp e he => by
      obtain ⟨h1, h2, h3, h4, -⟩ := hABJ' p hp
      exact ((hE p.1 h1 p.2.1 h2 h3 p.2.2.1 p.2.2.2 h4).1 e he).1
    have hselz : ∀ p ∈ ABJ, ∀ e ∈ E p.1 p.2.1 p.2.2.1 p.2.2.2,
        e.2 ∈ Vortex.cls part (P p.1) p.2.2.1 := fun p hp e he => by
      obtain ⟨h1, h2, h3, h4, -⟩ := hABJ' p hp
      exact ((hE p.1 h1 p.2.1 h2 h3 p.2.2.1 p.2.2.2 h4).1 e he).2.1
    -- every class against the reference class
    have hall : ∀ c : Fin (s + 2), c ≠ j₀ →
        dg (H ∪ U.biUnion D₂) v (Vortex.cls part (P b) c) =
          dg (H ∪ U.biUnion D₂) v (Vortex.cls part (P b) (j0 j₀)) := by
      intro c hc
      by_cases hc0 : c = j0 j₀
      · rw [hc0]
      have hs := sum_congr rfl (heq c hc)
      simp only [sum_add_distrib] at hs
      rw [hcnt (fun t => t.2.2.2.2.1) (fun e => e.1) (fun _ _ => rfl) hselx c hc hc0,
        hcnt (fun t => t.2.2.2.2.2) (fun e => e.2) (fun _ _ => rfl) hselz c hc hc0] at hs
      have hroute := (hE a ha b hb hab j₀ c hc).2 v
      have hH := surK_dfcK part P H a b j₀ c hvC
      rw [hdeg, hdeg]
      omega
    intro c c' hc hc'
    rw [hall c hc, hall c' hc']

end BKLOTGen.Bal
