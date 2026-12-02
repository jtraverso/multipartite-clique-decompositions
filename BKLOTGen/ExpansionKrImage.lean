/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.ExpansionKr

/-!
# Fact 6.3 for `K_r`: the identification `φ₁` maps `Gin` bijectively onto `Gatt`

For an edge `e = x y` of `G` (`x < y`, classes `c x ≠ c y`), the expansion `expE e` consists of
the `C(r,2) - 1` edges of the clique on `{u e j}` other than `u e (c x) u e (c y)`, and the edges
`κ x – u e (c y)`, `κ y – u e (c x)`. Under `φ₁` (`κ ↦` original vertex, `u e (c x) ↦ x`,
`u e j ↦ a e j` otherwise) they go onto `e` and the `C(r,2)` edges of the clique `attS e` attached
at `x` (`image_expE`). Counting shows that `φ₁` is injective on `expE e` (`injOn_expE`); the
images of different edges are disjoint, so `φ₁` maps `Gin` bijectively onto `Gatt = G ∪ Att`
(`Gin_image`, `Gin_φinj`).
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen

namespace KEInput

variable {t : ℕ} (J : KEInput t)

/-- The input is valid: an `r`-partite edge set below `β`. -/
structure EValid : Prop where
  lt_β : ∀ e ∈ J.G, ∀ v ∈ e, v < J.β
  cross : ∀ x y, s(x, y) ∈ J.G → J.c x ≠ J.c y

variable {J}

lemma mem_attS {e : Sym2 ℕ} {v : ℕ} :
    v ∈ J.attS e ↔ v = emin e ∨ ∃ j, j ≠ J.c (emin e) ∧ J.a e j = v := by
  unfold attS
  rw [mem_insert, mem_image]
  simp only [mem_erase, mem_univ, and_true]

lemma card_attS {e : Sym2 ℕ} (hx : emin e < J.β) : #(J.attS e) = t + 1 := by
  unfold attS
  rw [card_insert_of_notMem, card_image_of_injective _ (fun j j' h => (J.a_inj h).2),
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  intro h
  obtain ⟨j, -, hj⟩ := mem_image.1 h
  exact absurd (hj ▸ J.β_le_cd _ j) (not_le.2 hx)

lemma a_mem_of_kE_attS {e : Sym2 ℕ} {g : Sym2 ℕ} (hg : g ∈ kE (J.attS e)) :
    ∃ j, J.a e j ∈ g := by
  obtain ⟨v, hv, w, hw, hvw, rfl⟩ := mem_kE.1 hg
  rcases mem_attS.1 hv with rfl | ⟨j, -, rfl⟩
  · rcases mem_attS.1 hw with rfl | ⟨j, -, rfl⟩
    · exact absurd rfl hvw
    · exact ⟨j, Sym2.mem_mk_right _ _⟩
  · exact ⟨j, Sym2.mem_mk_left _ _⟩

lemma lt_β_or_eq_of_attS {e : Sym2 ℕ} {v : ℕ} (hv : v ∈ J.attS e) (hvβ : v < J.β) :
    v = emin e := by
  rcases mem_attS.1 hv with h | ⟨j, -, rfl⟩
  · exact h
  · exact absurd (J.β_le_cd _ j) (not_le.2 hvβ)

/-- An edge with both ends below `β` is not in an attached clique. -/
lemma notMem_kE_attS {e g : Sym2 ℕ} (hg : ∀ v ∈ g, v < J.β) : g ∉ kE (J.attS e) := by
  intro h
  obtain ⟨j, hj⟩ := a_mem_of_kE_attS h
  exact absurd (hg _ hj) (not_lt.2 (J.β_le_cd _ j))

variable {e : Sym2 ℕ} (he : ∀ v ∈ e, v < J.β) (hc : J.c (emin e) ≠ J.c (emax e))
include he hc

/-- **Fact 6.3, one edge.** -/
theorem image_expE : (J.expE e).image (Sym2.map J.φ₁) = insert e (kE (J.attS e)) := by
  have hxβ := he _ (emin_mem e)
  have hyβ := he _ (emax_mem e)
  have hux : J.φ₁ (J.u e (J.c (emin e))) = emin e := by rw [J.φ₁_u he, if_pos rfl]
  have huj : ∀ j, j ≠ J.c (emin e) → J.φ₁ (J.u e j) = J.a e j := by
    intro j hj
    rw [J.φ₁_u he, if_neg hj]
  have haA : ∀ j, j ≠ J.c (emin e) → J.a e j ∈ J.attS e := fun j hj =>
    mem_attS.2 (Or.inr ⟨j, hj, rfl⟩)
  have hxA : emin e ∈ J.attS e := mem_attS.2 (Or.inl rfl)
  have hxa : ∀ j, emin e ≠ J.a e j := fun j h => absurd (h ▸ J.β_le_cd _ j) (not_le.2 hxβ)
  have hφA : ∀ j, J.φ₁ (J.u e j) ∈ J.attS e := by
    intro j
    by_cases hj : j = J.c (emin e)
    · rw [hj, hux]; exact hxA
    · rw [huj j hj]; exact haA j hj
  have hφinj : ∀ j j', J.φ₁ (J.u e j) = J.φ₁ (J.u e j') → j = j' := by
    intro j j' h
    by_cases hj : j = J.c (emin e) <;> by_cases hj' : j' = J.c (emin e)
    · rw [hj, hj']
    · rw [hj, hux, huj j' hj'] at h; exact absurd h (hxa j')
    · rw [hj', hux, huj j hj] at h; exact absurd h.symm (hxa j)
    · rw [huj j hj, huj j' hj'] at h; exact (J.a_inj h).2
  have hU : ∀ j, J.u e j ∈ univ.image (J.u e) := fun j => mem_image_of_mem _ (mem_univ j)
  have hune : ∀ {j j'}, j ≠ j' → J.u e j ≠ J.u e j' := fun hjj h => hjj (J.u_inj h).2
  -- membership in the expansion
  have hclq : ∀ j j', j ≠ j' → ¬ (j = J.c (emin e) ∧ j' = J.c (emax e)) →
      ¬ (j = J.c (emax e) ∧ j' = J.c (emin e)) → s(J.u e j, J.u e j') ∈ J.expE e := by
    intro j j' hjj h1 h2
    unfold expE
    refine mem_union_left _ (mem_erase.2 ⟨fun h => ?_, mem_kE_of (hU j) (hU j') (hune hjj)⟩)
    rcases Sym2.eq_iff.1 h with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact h1 ⟨(J.u_inj a1).2, (J.u_inj a2).2⟩
    · exact h2 ⟨(J.u_inj a1).2, (J.u_inj a2).2⟩
  have hq1 : s(J.κ (emin e), J.u e (J.c (emax e))) ∈ J.expE e := by
    unfold expE
    exact mem_union_right _ (mem_insert_self _ _)
  have hq2 : s(J.κ (emax e), J.u e (J.c (emin e))) ∈ J.expE e := by
    unfold expE
    exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
  -- the image of `κ x – u e (c y)`
  have himg1 : Sym2.map J.φ₁ s(J.κ (emin e), J.u e (J.c (emax e))) =
      s(emin e, J.a e (J.c (emax e))) := by
    rw [Sym2.map_mk, J.φ₁_κ hxβ, huj _ (fun h => hc h.symm)]
  have himg2 : Sym2.map J.φ₁ s(J.κ (emax e), J.u e (J.c (emin e))) = e := by
    rw [Sym2.map_mk, J.φ₁_κ hyβ, hux, Sym2.eq_swap, mk_emin_emax]
  -- preimages of the attached edges
  have hpre1 : ∀ j, j ≠ J.c (emin e) →
      s(emin e, J.a e j) ∈ (J.expE e).image (Sym2.map J.φ₁) := by
    intro j hj
    by_cases hjy : j = J.c (emax e)
    · subst hjy
      exact mem_image.2 ⟨_, hq1, himg1⟩
    · refine mem_image.2 ⟨_, hclq _ j (fun h => hj h.symm) (fun h => hjy h.2)
        (fun h => hc h.1), ?_⟩
      rw [Sym2.map_mk, hux, huj j hj]
  have hpre2 : ∀ j j', j ≠ J.c (emin e) → j' ≠ J.c (emin e) → j ≠ j' →
      s(J.a e j, J.a e j') ∈ (J.expE e).image (Sym2.map J.φ₁) := by
    intro j j' hj hj' hjj
    refine mem_image.2 ⟨_, hclq j j' hjj (fun h => hj h.1) (fun h => hj' h.2), ?_⟩
    rw [Sym2.map_mk, huj j hj, huj j' hj']
  ext g
  constructor
  · intro hg
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hg
    unfold expE at hf
    rcases mem_union.1 hf with hf | hf
    · obtain ⟨-, hfU⟩ := mem_erase.1 hf
      obtain ⟨v, hv, w, hw, hvw, rfl⟩ := mem_kE.1 hfU
      obtain ⟨j, -, rfl⟩ := mem_image.1 hv
      obtain ⟨j', -, rfl⟩ := mem_image.1 hw
      have hjj : j ≠ j' := fun h => hvw (h ▸ rfl)
      rw [Sym2.map_mk]
      exact mem_insert_of_mem (mem_kE_of (hφA j) (hφA j') (fun h => hjj (hφinj j j' h)))
    · rcases mem_insert.1 hf with rfl | hf
      · rw [himg1]
        exact mem_insert_of_mem (mem_kE_of hxA (haA _ (fun h => hc h.symm)) (hxa _))
      · rw [mem_singleton.1 hf, himg2]
        exact mem_insert_self _ _
  · intro hg
    rcases mem_insert.1 hg with hge | hg
    · rw [hge]
      exact mem_image.2 ⟨_, hq2, himg2⟩
    · obtain ⟨v, hv, w, hw, hvw, rfl⟩ := mem_kE.1 hg
      rcases mem_attS.1 hv with rfl | ⟨j, hj, rfl⟩ <;> rcases mem_attS.1 hw with rfl | ⟨j', hj', rfl⟩
      · exact absurd rfl hvw
      · exact hpre1 j' hj'
      · rw [Sym2.eq_swap]; exact hpre1 j hj
      · exact hpre2 j j' hj hj' (fun h => hvw (h ▸ rfl))

/-- **Fact 6.3, injectivity**: `φ₁` is injective on the edges of `expE e` (by counting). -/
theorem injOn_expE : Set.InjOn (Sym2.map J.φ₁) ↑(J.expE e) := by
  have hxβ := he _ (emin_mem e)
  have hcardU : #(univ.image (J.u e)) = t + 1 := by
    rw [card_image_of_injective _ (fun j j' h => (J.u_inj h).2), card_univ, Fintype.card_fin]
  have hp : s(J.u e (J.c (emin e)), J.u e (J.c (emax e))) ∈ kE (univ.image (J.u e)) :=
    mem_kE_of (mem_image_of_mem _ (mem_univ _)) (mem_image_of_mem _ (mem_univ _))
      (fun h => hc (J.u_inj h).2)
  have hkU : #(kE (univ.image (J.u e))) = (t + 1).choose 2 := by
    unfold kE
    rw [Sym2.card_image_offDiag, hcardU]
  have hkA : #(kE (J.attS e)) = (t + 1).choose 2 := by
    unfold kE
    rw [Sym2.card_image_offDiag, card_attS hxβ]
  have hle : #(J.expE e) ≤ (t + 1).choose 2 + 1 := by
    unfold expE
    have h1 := card_union_le ((kE (univ.image (J.u e))).erase
      s(J.u e (J.c (emin e)), J.u e (J.c (emax e))))
      {s(J.κ (emin e), J.u e (J.c (emax e))), s(J.κ (emax e), J.u e (J.c (emin e)))}
    have h2 := card_erase_of_mem hp
    have h3 : #({s(J.κ (emin e), J.u e (J.c (emax e))), s(J.κ (emax e), J.u e (J.c (emin e)))} :
        Finset (Sym2 ℕ)) ≤ 2 := (card_insert_le _ _).trans (by rw [card_singleton])
    have h4 : 0 < #(kE (univ.image (J.u e))) := card_pos.2 ⟨_, hp⟩
    omega
  have hcard : #((J.expE e).image (Sym2.map J.φ₁)) = #(J.expE e) := by
    refine le_antisymm card_image_le ?_
    rw [image_expE he hc, card_insert_of_notMem (notMem_kE_attS he), hkA]
    exact hle
  exact card_image_iff.1 hcard

omit he hc

/-- **Fact 6.3**: `φ₁` maps `Gin` onto `Gatt`. -/
theorem Gin_image (hv : J.EValid) : J.Gin.image (Sym2.map J.φ₁) = J.Gatt := by
  have hc : ∀ e ∈ J.G, J.c (emin e) ≠ J.c (emax e) := fun e he =>
    hv.cross _ _ (by rw [mk_emin_emax]; exact he)
  unfold Gin Gatt Att
  rw [biUnion_image, biUnion_congr rfl (fun e he => image_expE (hv.lt_β e he) (hc e he))]
  ext g
  rw [mem_biUnion, mem_union, mem_biUnion]
  constructor
  · rintro ⟨e, he, h⟩
    rcases mem_insert.1 h with rfl | h
    · exact Or.inl he
    · exact Or.inr ⟨e, he, h⟩
  · rintro (h | ⟨e, he, h⟩)
    · exact ⟨g, h, mem_insert_self _ _⟩
    · exact ⟨e, he, mem_insert_of_mem h⟩

/-- **Fact 6.3**: `φ₁` is injective on the edges of `Gin`. -/
theorem Gin_φinj (hv : J.EValid) : ∀ f ∈ J.Gin, ∀ f' ∈ J.Gin,
    f.map J.φ₁ = f'.map J.φ₁ → f = f' := by
  have hc : ∀ e ∈ J.G, J.c (emin e) ≠ J.c (emax e) := fun e he =>
    hv.cross _ _ (by rw [mk_emin_emax]; exact he)
  intro f hf f' hf' h
  obtain ⟨e, he, hfe⟩ := mem_biUnion.1 hf
  obtain ⟨e', he', hfe'⟩ := mem_biUnion.1 hf'
  have him : f.map J.φ₁ ∈ insert e (kE (J.attS e)) := by
    rw [← image_expE (hv.lt_β e he) (hc e he)]
    exact mem_image_of_mem _ hfe
  have him' : f.map J.φ₁ ∈ insert e' (kE (J.attS e')) := by
    rw [h, ← image_expE (hv.lt_β e' he') (hc e' he')]
    exact mem_image_of_mem _ hfe'
  by_cases hee : e = e'
  · subst hee
    exact injOn_expE (hv.lt_β e he) (hc e he) hfe hfe' h
  · exfalso
    rcases mem_insert.1 him with h1 | h1 <;> rcases mem_insert.1 him' with h2 | h2
    · exact hee (h1.symm.trans h2)
    · rw [h1] at h2; exact notMem_kE_attS (hv.lt_β e he) h2
    · rw [h2] at h1; exact notMem_kE_attS (hv.lt_β e' he') h1
    · obtain ⟨j, hj⟩ := a_mem_of_kE_attS h1
      obtain ⟨v, hv1, w, hw, -, hvw⟩ := mem_kE.1 h2
      rw [← hvw] at hj
      have hin : J.a e j ∈ J.attS e' := by
        rcases Sym2.mem_iff.1 hj with rfl | rfl
        · exact hv1
        · exact hw
      rcases mem_attS.1 hin with h3 | ⟨j', -, h3⟩
      · exact absurd (h3 ▸ J.β_le_cd _ j) (not_le.2 (hv.lt_β e' he' _ (emin_mem e')))
      · exact hee (J.a_inj h3).1.symm

end KEInput

end BKLOTGen
