/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.TransformerKr

/-!
# The algebra of `K_r`-decompositions, transformers and absorbers

`HasKDecomp r E`: the edge set `E` is an edge-disjoint union of cliques on `r`-sets. Such
decompositions add up over edge-disjoint unions (`HasKDecomp.union`) and are carried along maps
injective on their vertices (`IsKDecomp.image`), which is how the abstract absorbers on `ℕ` are
transported into the host graph.

A `K_r`-*transformer* between `H` and `H'` is an edge set `T`, edge-disjoint from both, such that
`T ∪ H` and `T ∪ H'` have `K_r`-decompositions; an *absorber* for `H` is an edge set `A`,
edge-disjoint from `H`, such that `A` and `A ∪ H` have `K_r`-decompositions. The combinatorial core
of Lemmas 6.4 and 6.5 of Barber–Kühn–Lo–Osthus–Taylor:

* `IsKTransformer.compose64`: if `T₁` is a `(G_in, G_att)`-transformer, `T₂` a
  `(G_in, M)`-transformer, `G_att = H ∪ Att` with `Att` decomposable, and all pieces edge-disjoint,
  then `T₁ ∪ T₂ ∪ G_in ∪ Att` is an `(H, M)`-transformer;
* `IsKTransformer.absorber65`: if `T'` is an `(H, M)`-transformer and `T''` a `(K, M)`-transformer
  with `K` decomposable and all pieces edge-disjoint, then `T' ∪ T'' ∪ M ∪ K` is an absorber
  for `H`.
-/

@[expose] public section

open Finset

namespace BKLOTGen

variable {β γ : Type*} [DecidableEq β] [DecidableEq γ]

/-- `E` has a `K_r`-decomposition. -/
def HasKDecomp (r : ℕ) (E : Finset (Sym2 β)) : Prop := ∃ D, IsKDecomp r E D

lemma kE_subset_of_mem {r : ℕ} {E : Finset (Sym2 β)} {D : Finset (Finset β)} (h : IsKDecomp r E D)
    {s : Finset β} (hs : s ∈ D) : kE s ⊆ E := by
  rw [← h.2.2]
  exact subset_biUnion_of_mem kE hs

lemma IsKDecomp.empty (r : ℕ) : IsKDecomp r (∅ : Finset (Sym2 β)) ∅ :=
  ⟨fun s hs => absurd hs (notMem_empty s), fun s hs => absurd hs (notMem_empty s),
    biUnion_empty⟩

lemma HasKDecomp.empty (r : ℕ) : HasKDecomp r (∅ : Finset (Sym2 β)) := ⟨∅, IsKDecomp.empty r⟩

lemma IsKDecomp.union {r : ℕ} {E E' : Finset (Sym2 β)} {D D' : Finset (Finset β)}
    (h : IsKDecomp r E D) (h' : IsKDecomp r E' D') (hd : Disjoint E E') :
    IsKDecomp r (E ∪ E') (D ∪ D') := by
  refine ⟨fun s hs => ?_, fun s hs t ht hst => ?_, by rw [union_biUnion, h.2.2, h'.2.2]⟩
  · rcases mem_union.1 hs with hs | hs
    · exact h.1 s hs
    · exact h'.1 s hs
  · rcases mem_union.1 hs with hs | hs <;> rcases mem_union.1 ht with ht | ht
    · exact h.2.1 s hs t ht hst
    · exact hd.mono (kE_subset_of_mem h hs) (kE_subset_of_mem h' ht)
    · exact (hd.mono (kE_subset_of_mem h ht) (kE_subset_of_mem h' hs)).symm
    · exact h'.2.1 s hs t ht hst

lemma HasKDecomp.union {r : ℕ} {E E' : Finset (Sym2 β)} (h : HasKDecomp r E)
    (h' : HasKDecomp r E') (hd : Disjoint E E') : HasKDecomp r (E ∪ E') := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨D', hD'⟩ := h'
  exact ⟨D ∪ D', hD.union hD' hd⟩

lemma HasKDecomp.congr {r : ℕ} {E E' : Finset (Sym2 β)} (h : HasKDecomp r E) (he : E = E') :
    HasKDecomp r E' := he ▸ h

/-! ### Images -/

lemma kE_image {f : β → γ} {s : Finset β} (hf : Set.InjOn f s) :
    kE (s.image f) = (kE s).image (Sym2.map f) := by
  ext g
  rw [mem_kE, mem_image]
  constructor
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    obtain ⟨u, hu, rfl⟩ := mem_image.1 ha
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hb
    exact ⟨s(u, v), mem_kE_of hu hv (fun h => hab (h ▸ rfl)), rfl⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_kE.1 he
    exact ⟨f u, mem_image_of_mem f hu, f v, mem_image_of_mem f hv,
      fun h => huv (hf hu hv h), rfl⟩

/-- A map injective on the vertices of the cliques carries a `K_r`-decomposition to one of the
image. -/
lemma IsKDecomp.image {r : ℕ} {E : Finset (Sym2 β)} {D : Finset (Finset β)} (h : IsKDecomp r E D)
    {f : β → γ} (hf : Set.InjOn f ↑(D.biUnion id)) :
    IsKDecomp r (E.image (Sym2.map f)) (D.image (image f)) := by
  have hfs : ∀ s ∈ D, Set.InjOn f ↑s := fun s hs => hf.mono (by
    intro v hv
    exact mem_coe.2 (mem_biUnion.2 ⟨s, hs, hv⟩))
  refine ⟨fun s' hs' => ?_, fun s' hs' t' ht' hst => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := mem_image.1 hs'
    rw [card_image_of_injOn (hfs s hs), h.1 s hs]
  · obtain ⟨s, hs, rfl⟩ := mem_image.1 hs'
    obtain ⟨t, ht, rfl⟩ := mem_image.1 ht'
    have hne : s ≠ t := fun h' => hst (h' ▸ rfl)
    rw [kE_image (hfs s hs), kE_image (hfs t ht), Finset.disjoint_left]
    intro g hg₁ hg₂
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hg₁
    obtain ⟨b, hb, hab⟩ := mem_image.1 hg₂
    obtain ⟨u, hu, v, hv, -, rfl⟩ := mem_kE.1 ha
    obtain ⟨u', hu', v', hv', -, rfl⟩ := mem_kE.1 hb
    have hD : ∀ w ∈ s, w ∈ (↑(D.biUnion id) : Set β) := fun w hw =>
      mem_coe.2 (mem_biUnion.2 ⟨s, hs, hw⟩)
    have hD' : ∀ w ∈ t, w ∈ (↑(D.biUnion id) : Set β) := fun w hw =>
      mem_coe.2 (mem_biUnion.2 ⟨t, ht, hw⟩)
    have heq : s(u', v') = s(u, v) := by
      simp only [Sym2.map_mk] at hab
      rcases Sym2.eq_iff.1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hf (hD' u' hu') (hD u hu) h1, hf (hD' v' hv') (hD v hv) h2]
      · rw [hf (hD' u' hu') (hD v hv) h1, hf (hD' v' hv') (hD u hu) h2, Sym2.eq_swap]
    exact Finset.disjoint_left.1 (h.2.1 s hs t ht hne) ha (heq ▸ hb)
  · rw [← h.2.2, biUnion_image, image_biUnion]
    exact biUnion_congr rfl fun s hs => kE_image (hfs s hs)

/-! ### Transformers and absorbers -/

/-- `T` is a `K_r`-transformer between `H` and `H'`. -/
def IsKTransformer (r : ℕ) (T H H' : Finset (Sym2 β)) : Prop :=
  Disjoint T H ∧ Disjoint T H' ∧ HasKDecomp r (T ∪ H) ∧ HasKDecomp r (T ∪ H')

/-- `A` is a `K_r`-absorber for `H`. -/
def IsKAbsorber (r : ℕ) (A H : Finset (Sym2 β)) : Prop :=
  Disjoint A H ∧ HasKDecomp r A ∧ HasKDecomp r (A ∪ H)

/-- **Lemma 6.4, combinatorial core.** -/
theorem IsKTransformer.compose64 {r : ℕ} {H M Gin Att T₁ T₂ : Finset (Sym2 β)}
    (h₁ : IsKTransformer r T₁ Gin (H ∪ Att)) (h₂ : IsKTransformer r T₂ Gin M)
    (hAtt : HasKDecomp r Att) (hHA : Disjoint H Att)
    (d12 : Disjoint T₁ T₂) (d1M : Disjoint T₁ M) (d2A : Disjoint T₂ (H ∪ Att))
    (dGA : Disjoint Gin (H ∪ Att)) (dGM : Disjoint Gin M) (dAM : Disjoint (H ∪ Att) M) :
    IsKTransformer r (T₁ ∪ T₂ ∪ Gin ∪ Att) H M := by
  obtain ⟨d1G, d1A, k1G, k1A⟩ := h₁
  obtain ⟨d2G, d2M, k2G, k2M⟩ := h₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨disjoint_union_left.2
      ⟨d1A.mono_right subset_union_left, d2A.mono_right subset_union_left⟩,
      dGA.mono_right subset_union_left⟩, hHA.symm⟩
  · exact disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨d1M, d2M⟩, dGM⟩,
      dAM.mono_left subset_union_right⟩
  · -- `T ∪ H = (T₁ ∪ (H ∪ Att)) ∪ (T₂ ∪ Gin)`
    refine (k1A.union k2G ?_).congr ?_
    · refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨d12, d1G⟩,
        disjoint_union_right.2 ⟨d2A.symm, dGA.symm⟩⟩
    · ext g
      simp only [mem_union]
      tauto
  · -- `T ∪ M = (T₁ ∪ Gin) ∪ (T₂ ∪ M) ∪ Att`
    have hdA : Disjoint (T₁ ∪ Gin ∪ (T₂ ∪ M)) Att := by
      refine disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨?_, ?_⟩, disjoint_union_left.2 ⟨?_, ?_⟩⟩
      · exact d1A.mono_right subset_union_right
      · exact dGA.mono_right subset_union_right
      · exact d2A.mono_right subset_union_right
      · exact (dAM.mono_left subset_union_right).symm
    refine ((k1G.union k2M ?_).union hAtt hdA).congr ?_
    · exact disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨d12, d1M⟩,
        disjoint_union_right.2 ⟨d2G.symm, dGM⟩⟩
    · ext g
      simp only [mem_union]
      tauto

/-- **Lemma 6.5, combinatorial core.** -/
theorem IsKTransformer.absorber65 {r : ℕ} {H K M T' T'' : Finset (Sym2 β)}
    (h' : IsKTransformer r T' H M) (h'' : IsKTransformer r T'' K M) (hK : HasKDecomp r K)
    (d12 : Disjoint T' T'') (d1K : Disjoint T' K) (d2H : Disjoint T'' H) (dHK : Disjoint H K)
    (dHM : Disjoint H M) (dKM : Disjoint K M) :
    IsKAbsorber r (T' ∪ T'' ∪ M ∪ K) H := by
  obtain ⟨d1H, d1M, k1H, k1M⟩ := h'
  obtain ⟨d2K, d2M, k2K, k2M⟩ := h''
  refine ⟨?_, ?_, ?_⟩
  · exact disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨d1H, d2H⟩,
      dHM.symm⟩, dHK.symm⟩
  · -- `A = (T' ∪ M) ∪ (T'' ∪ K)`
    refine (k1M.union k2K ?_).congr ?_
    · exact disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨d12, d1K⟩,
        disjoint_union_right.2 ⟨d2M.symm, dKM.symm⟩⟩
    · ext g
      simp only [mem_union]
      tauto
  · -- `A ∪ H = (T' ∪ H) ∪ (T'' ∪ M) ∪ K`
    have hdK : Disjoint (T' ∪ H ∪ (T'' ∪ M)) K := by
      refine disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨d1K, dHK⟩,
        disjoint_union_left.2 ⟨d2K, dKM.symm⟩⟩
    refine ((k1H.union k2M ?_).union hK hdK).congr ?_
    · exact disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨d12, d1M⟩,
        disjoint_union_right.2 ⟨d2H.symm, dHM⟩⟩
    · ext g
      simp only [mem_union]
      tauto

end BKLOTGen
