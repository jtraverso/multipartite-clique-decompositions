/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Transformers for `K_r` (Lemma 6.1 of Barber–Kühn–Lo–Osthus–Taylor, Claim 1)

Data (`KTData`): an edge set `H` with vertices in `X`, a map `φ` (the identification `H → H'`,
`H' = φ(H)`), for every edge `e` a set `Z e` (the `r - 2` vertices completing `e` to a clique), for
every vertex `x` a set `S x` and two families `F₁ x`, `F₂ x` of `(r-1)`-sets (perfect
`K_{r-1}`-matchings of `S x ∪ Z x` and of `S x`). The cliques are

* `e ∪ Z e` and `φ(e) ∪ Z e` (`e ∈ H`),
* `{φ x} ∪ C`, `{x} ∪ C'` and `{x} ∪ C`, `{φ x} ∪ C'` (`C ∈ F₁ x`, `C' ∈ F₂ x`).

With `A = ⋃ₑ K(e ∪ Z e)`, `B = ⋃ₓ (⋃_{C ∈ F₁ x} K({φ x} ∪ C) ∪ ⋃_{C ∈ F₂ x} K({x} ∪ C))` and the
primed versions, the transformer is `T = (A - H) ∪ B`. Claim 1 of the article: `T` is also
`(A' - H') ∪ B'` (`KTData.T_eq`), it is edge-disjoint from `H` and `H'`, and `T ∪ H = A ∪ B`,
`T ∪ H' = A' ∪ B'` are the edge sets of the two families of cliques (`KTData.transformer`). The
edge-disjointness of each family of cliques is a hypothesis here; in Claim 2 it comes from the
freshness of the embedded vertices.
-/

@[expose] public section

open Finset

namespace BKLOTGen

variable {β : Type*} [DecidableEq β]

/-- The edges of the clique on `s`. -/
def kE (s : Finset β) : Finset (Sym2 β) := s.offDiag.image Sym2.mk.uncurry

lemma mem_kE {s : Finset β} {f : Sym2 β} :
    f ∈ kE s ↔ ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ s(u, v) = f := by
  unfold kE
  rw [mem_image]
  constructor
  · rintro ⟨⟨u, v⟩, h, rfl⟩
    rw [mem_offDiag] at h
    exact ⟨u, h.1, v, h.2.1, h.2.2, rfl⟩
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    exact ⟨(u, v), mem_offDiag.2 ⟨hu, hv, huv⟩, rfl⟩

lemma mem_kE_of {s : Finset β} {u v : β} (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v) :
    s(u, v) ∈ kE s := mem_kE.2 ⟨u, hu, v, hv, huv, rfl⟩

/-- A `K_r`-decomposition of an edge set: `r`-sets whose cliques are pairwise edge-disjoint and
cover exactly the edge set. -/
def IsKDecomp (r : ℕ) (E : Finset (Sym2 β)) (D : Finset (Finset β)) : Prop :=
  (∀ s ∈ D, #s = r) ∧ (∀ s ∈ D, ∀ t ∈ D, s ≠ t → Disjoint (kE s) (kE t)) ∧ D.biUnion kE = E

/-- The data of a `K_r`-transformer. -/
structure KTData (β : Type*) where
  H : Finset (Sym2 β)
  X : Finset β
  φ : β → β
  Z : Sym2 β → Finset β
  S : β → Finset β
  F₁ : β → Finset (Finset β)
  F₂ : β → Finset (Finset β)

namespace KTData

variable (D : KTData β)

/-- The identified edge set `H' = φ(H)`. -/
def H' : Finset (Sym2 β) := D.H.image (Sym2.map D.φ)

/-- Edges of the cliques `e ∪ Z e`. -/
def A : Finset (Sym2 β) := D.H.biUnion fun e => kE (e.toFinset ∪ D.Z e)

/-- Edges of the cliques `φ(e) ∪ Z e`. -/
def A' : Finset (Sym2 β) := D.H.biUnion fun e => kE ((e.map D.φ).toFinset ∪ D.Z e)

/-- Edges of the cliques `{φ x} ∪ C` (`C ∈ F₁ x`) and `{x} ∪ C` (`C ∈ F₂ x`). -/
def B : Finset (Sym2 β) :=
  D.X.biUnion fun x => (D.F₁ x).biUnion (fun C => kE (insert (D.φ x) C)) ∪
    (D.F₂ x).biUnion (fun C => kE (insert x C))

/-- Edges of the cliques `{x} ∪ C` (`C ∈ F₁ x`) and `{φ x} ∪ C` (`C ∈ F₂ x`). -/
def B' : Finset (Sym2 β) :=
  D.X.biUnion fun x => (D.F₁ x).biUnion (fun C => kE (insert x C)) ∪
    (D.F₂ x).biUnion (fun C => kE (insert (D.φ x) C))

/-- The transformer. -/
def T : Finset (Sym2 β) := (D.A \ D.H) ∪ D.B

/-- The cliques decomposing `T ∪ H`. -/
def fam : Finset (Finset β) :=
  D.H.image (fun e => e.toFinset ∪ D.Z e) ∪
    D.X.biUnion fun x => (D.F₁ x).image (insert (D.φ x)) ∪ (D.F₂ x).image (insert x)

/-- The cliques decomposing `T ∪ H'`. -/
def fam' : Finset (Finset β) :=
  D.H.image (fun e => (e.map D.φ).toFinset ∪ D.Z e) ∪
    D.X.biUnion fun x => (D.F₁ x).image (insert x) ∪ (D.F₂ x).image (insert (D.φ x))

/-- A vertex outside all edges of `H` and `H'`. -/
def Fresh (w : β) : Prop := ∀ e ∈ D.H, w ∉ e ∧ w ∉ e.map D.φ

/-- The conditions (a)–(m) of the article needed for Claim 1. -/
structure Valid : Prop where
  ndiag : ∀ e ∈ D.H, ¬ e.IsDiag
  ndiag' : ∀ e ∈ D.H, ¬ (e.map D.φ).IsDiag
  endX : ∀ e ∈ D.H, ∀ v ∈ e, v ∈ D.X
  Zfresh : ∀ e ∈ D.H, ∀ z ∈ D.Z e, D.Fresh z
  Sfresh : ∀ x ∈ D.X, ∀ v ∈ D.S x, D.Fresh v
  F₁sub : ∀ x ∈ D.X, ∀ C ∈ D.F₁ x, ∀ v ∈ C, v ∈ D.S x ∨ ∃ e ∈ D.H, x ∈ e ∧ v ∈ D.Z e
  F₂sub : ∀ x ∈ D.X, ∀ C ∈ D.F₂ x, C ⊆ D.S x
  F₁covZ : ∀ x ∈ D.X, ∀ e ∈ D.H, x ∈ e → ∀ z ∈ D.Z e, ∃ C ∈ D.F₁ x, z ∈ C
  F₁covS : ∀ x ∈ D.X, ∀ v ∈ D.S x, ∃ C ∈ D.F₁ x, v ∈ C
  F₂covS : ∀ x ∈ D.X, ∀ v ∈ D.S x, ∃ C ∈ D.F₂ x, v ∈ C

variable {D}

lemma mem_B₁ {x : β} (hx : x ∈ D.X) {C : Finset β} (hC : C ∈ D.F₁ x) {f : Sym2 β}
    (hf : f ∈ kE (insert (D.φ x) C)) : f ∈ D.B :=
  mem_biUnion.2 ⟨x, hx, mem_union_left _ (mem_biUnion.2 ⟨C, hC, hf⟩)⟩

lemma mem_B₂ {x : β} (hx : x ∈ D.X) {C : Finset β} (hC : C ∈ D.F₂ x) {f : Sym2 β}
    (hf : f ∈ kE (insert x C)) : f ∈ D.B :=
  mem_biUnion.2 ⟨x, hx, mem_union_right _ (mem_biUnion.2 ⟨C, hC, hf⟩)⟩

lemma mem_B'₁ {x : β} (hx : x ∈ D.X) {C : Finset β} (hC : C ∈ D.F₁ x) {f : Sym2 β}
    (hf : f ∈ kE (insert x C)) : f ∈ D.B' :=
  mem_biUnion.2 ⟨x, hx, mem_union_left _ (mem_biUnion.2 ⟨C, hC, hf⟩)⟩

lemma mem_B'₂ {x : β} (hx : x ∈ D.X) {C : Finset β} (hC : C ∈ D.F₂ x) {f : Sym2 β}
    (hf : f ∈ kE (insert (D.φ x) C)) : f ∈ D.B' :=
  mem_biUnion.2 ⟨x, hx, mem_union_right _ (mem_biUnion.2 ⟨C, hC, hf⟩)⟩

lemma notMem_H_of_fresh {w : β} (hw : D.Fresh w) {f : Sym2 β} (hf : w ∈ f) :
    f ∉ D.H ∧ f ∉ D.H' := by
  refine ⟨fun h => (hw f h).1 hf, fun h => ?_⟩
  obtain ⟨e, he, rfl⟩ := mem_image.1 h
  exact (hw e he).2 hf

variable (hv : D.Valid)
include hv

lemma fresh_of_F₁ {x : β} (hx : x ∈ D.X) {C : Finset β} (hC : C ∈ D.F₁ x) {v : β}
    (hvC : v ∈ C) : D.Fresh v := by
  rcases hv.F₁sub x hx C hC v hvC with h | ⟨e, he, -, hz⟩
  · exact hv.Sfresh x hx v h
  · exact hv.Zfresh e he v hz

lemma fresh_of_F₂ {x : β} (hx : x ∈ D.X) {C : Finset β} (hC : C ∈ D.F₂ x) {v : β}
    (hvC : v ∈ C) : D.Fresh v :=
  hv.Sfresh x hx v (hv.F₂sub x hx C hC hvC)

/-! ### The individual edge types -/

/-- `x – v`, `v ∈ S x`. -/
lemma xS (x : β) (hx : x ∈ D.X) (v : β) (hvS : v ∈ D.S x) (hne : x ≠ v) :
    s(x, v) ∈ D.B ∧ s(x, v) ∈ D.B' := by
  obtain ⟨C₁, hC₁, hv₁⟩ := hv.F₁covS x hx v hvS
  obtain ⟨C₂, hC₂, hv₂⟩ := hv.F₂covS x hx v hvS
  exact ⟨mem_B₂ hx hC₂ (mem_kE_of (mem_insert_self _ _) (mem_insert_of_mem hv₂) hne),
    mem_B'₁ hx hC₁ (mem_kE_of (mem_insert_self _ _) (mem_insert_of_mem hv₁) hne)⟩

/-- `φ x – v`, `v ∈ S x`. -/
lemma φxS (x : β) (hx : x ∈ D.X) (v : β) (hvS : v ∈ D.S x) (hne : D.φ x ≠ v) :
    s(D.φ x, v) ∈ D.B ∧ s(D.φ x, v) ∈ D.B' := by
  obtain ⟨C₁, hC₁, hv₁⟩ := hv.F₁covS x hx v hvS
  obtain ⟨C₂, hC₂, hv₂⟩ := hv.F₂covS x hx v hvS
  exact ⟨mem_B₁ hx hC₁ (mem_kE_of (mem_insert_self _ _) (mem_insert_of_mem hv₁) hne),
    mem_B'₂ hx hC₂ (mem_kE_of (mem_insert_self _ _) (mem_insert_of_mem hv₂) hne)⟩

/-- `x – z`, `z ∈ Z e`, `x ∈ e`. -/
lemma xZ {e : Sym2 β} (he : e ∈ D.H) {x : β} (hxe : x ∈ e) {z : β} (hz : z ∈ D.Z e)
    (hne : x ≠ z) : s(x, z) ∈ D.A \ D.H ∧ s(x, z) ∈ D.B' := by
  have hx := hv.endX e he x hxe
  obtain ⟨C, hC, hzC⟩ := hv.F₁covZ x hx e he hxe z hz
  refine ⟨mem_sdiff.2 ⟨mem_biUnion.2 ⟨e, he, mem_kE_of (mem_union_left _ (Sym2.mem_toFinset.2 hxe))
    (mem_union_right _ hz) hne⟩, (notMem_H_of_fresh (hv.Zfresh e he z hz)
      (Sym2.mem_mk_right _ _)).1⟩, ?_⟩
  exact mem_B'₁ hx hC (mem_kE_of (mem_insert_self _ _) (mem_insert_of_mem hzC) hne)

/-- `φ x – z`, `z ∈ Z e`, `x ∈ e`. -/
lemma φxZ {e : Sym2 β} (he : e ∈ D.H) {x : β} (hxe : x ∈ e) {z : β} (hz : z ∈ D.Z e)
    (hne : D.φ x ≠ z) : s(D.φ x, z) ∈ D.A' \ D.H' ∧ s(D.φ x, z) ∈ D.B := by
  have hx := hv.endX e he x hxe
  obtain ⟨C, hC, hzC⟩ := hv.F₁covZ x hx e he hxe z hz
  have hφ : D.φ x ∈ (e.map D.φ).toFinset := Sym2.mem_toFinset.2 (Sym2.mem_map.2 ⟨x, hxe, rfl⟩)
  refine ⟨mem_sdiff.2 ⟨mem_biUnion.2 ⟨e, he, mem_kE_of (mem_union_left _ hφ)
    (mem_union_right _ hz) hne⟩, (notMem_H_of_fresh (hv.Zfresh e he z hz)
      (Sym2.mem_mk_right _ _)).2⟩, ?_⟩
  exact mem_B₁ hx hC (mem_kE_of (mem_insert_self _ _) (mem_insert_of_mem hzC) hne)

/-- `z – z'` inside `Z e`. -/
lemma ZZ {e : Sym2 β} (he : e ∈ D.H) {z z' : β} (hz : z ∈ D.Z e) (hz' : z' ∈ D.Z e)
    (hne : z ≠ z') : s(z, z') ∈ D.A \ D.H ∧ s(z, z') ∈ D.A' \ D.H' := by
  have hfr := notMem_H_of_fresh (hv.Zfresh e he z hz) (Sym2.mem_mk_left z z')
  exact ⟨mem_sdiff.2 ⟨mem_biUnion.2 ⟨e, he, mem_kE_of (mem_union_right _ hz)
      (mem_union_right _ hz') hne⟩, hfr.1⟩,
    mem_sdiff.2 ⟨mem_biUnion.2 ⟨e, he, mem_kE_of (mem_union_right _ hz)
      (mem_union_right _ hz') hne⟩, hfr.2⟩⟩

/-- A vertex of a clique of `F₁ x` is in `S x` or in some `Z e` with `x ∈ e`; the edge from `x` or
`φ x` to it is in both sides. -/
lemma xF₁ (x : β) (hx : x ∈ D.X) {C : Finset β} (hC : C ∈ D.F₁ x) {v : β} (hvC : v ∈ C) :
    (x ≠ v → s(x, v) ∈ (D.A \ D.H) ∪ D.B ∧ s(x, v) ∈ D.B') ∧
      (D.φ x ≠ v → s(D.φ x, v) ∈ (D.A' \ D.H') ∪ D.B' ∧ s(D.φ x, v) ∈ D.B) := by
  rcases hv.F₁sub x hx C hC v hvC with hS | ⟨e, he, hxe, hz⟩
  · exact ⟨fun h => ⟨mem_union_right _ (xS hv x hx v hS h).1, (xS hv x hx v hS h).2⟩,
      fun h => ⟨mem_union_right _ (φxS hv x hx v hS h).2, (φxS hv x hx v hS h).1⟩⟩
  · exact ⟨fun h => ⟨mem_union_left _ (xZ hv he hxe hz h).1, (xZ hv he hxe hz h).2⟩,
      fun h => ⟨mem_union_left _ (φxZ hv he hxe hz h).1, (φxZ hv he hxe hz h).2⟩⟩

omit hv in
/-- Every edge of a clique `{y} ∪ C`, `y ∉ C` not required: one endpoint is in `C`. -/
lemma kE_insert_cases {y : β} {C : Finset β} {f : Sym2 β} (hf : f ∈ kE (insert y C)) :
    (∃ v ∈ C, y ≠ v ∧ f = s(y, v)) ∨ ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ f = s(u, v) := by
  obtain ⟨u, hu, v, hv', huv, rfl⟩ := mem_kE.1 hf
  rw [mem_insert] at hu hv'
  rcases hu with rfl | hu <;> rcases hv' with rfl | hv'
  · exact absurd rfl huv
  · exact Or.inl ⟨v, hv', huv, rfl⟩
  · exact Or.inl ⟨u, hu, fun h => huv h.symm, Sym2.eq_swap⟩
  · exact Or.inr ⟨u, hu, v, hv', huv, rfl⟩

omit hv in
/-- Every edge of `e ∪ Z e` other than `e` meets `Z e`. -/
lemma kE_edge_cases {e : Sym2 β} {Z : Finset β} {f : Sym2 β} (hf : f ∈ kE (e.toFinset ∪ Z)) :
    f = e ∨ (∃ x ∈ e, ∃ z ∈ Z, x ≠ z ∧ f = s(x, z)) ∨ ∃ z ∈ Z, ∃ z' ∈ Z, z ≠ z' ∧ f = s(z, z') := by
  obtain ⟨u, hu, v, hv', huv, rfl⟩ := mem_kE.1 hf
  rw [mem_union, Sym2.mem_toFinset] at hu hv'
  rcases hu with hu | hu <;> rcases hv' with hv' | hv'
  · exact Or.inl ((Sym2.mem_and_mem_iff huv).1 ⟨hu, hv'⟩).symm
  · exact Or.inr (Or.inl ⟨u, hu, v, hv', huv, rfl⟩)
  · exact Or.inr (Or.inl ⟨v, hv', u, hu, fun h => huv h.symm, Sym2.eq_swap⟩)
  · exact Or.inr (Or.inr ⟨u, hu, v, hv', huv, rfl⟩)

/-- **Claim 1, the identity**: `(A - H) ∪ B = (A' - H') ∪ B'`. -/
theorem T_eq : D.T = (D.A' \ D.H') ∪ D.B' := by
  apply subset_antisymm
  · intro f hf
    rcases mem_union.1 hf with hA | hB
    · obtain ⟨hA, hnH⟩ := mem_sdiff.1 hA
      obtain ⟨e, he, hfe⟩ := mem_biUnion.1 hA
      rcases kE_edge_cases hfe with rfl | ⟨x, hxe, z, hz, hne, rfl⟩ | ⟨z, hz, z', hz', hne, rfl⟩
      · exact absurd he hnH
      · exact mem_union_right _ (xZ hv he hxe hz hne).2
      · exact mem_union_left _ (ZZ hv he hz hz' hne).2
    · obtain ⟨x, hx, hxB⟩ := mem_biUnion.1 hB
      rcases mem_union.1 hxB with h₁ | h₂
      · obtain ⟨C, hC, hfC⟩ := mem_biUnion.1 h₁
        rcases kE_insert_cases hfC with ⟨v, hvC, hne, rfl⟩ | ⟨u, hu, v, hv', huv, rfl⟩
        · exact ((xF₁ hv x hx hC hvC).2 hne).1
        · exact mem_union_right _ (mem_B'₁ hx hC
            (mem_kE_of (mem_insert_of_mem hu) (mem_insert_of_mem hv') huv))
      · obtain ⟨C, hC, hfC⟩ := mem_biUnion.1 h₂
        rcases kE_insert_cases hfC with ⟨v, hvC, hne, rfl⟩ | ⟨u, hu, v, hv', huv, rfl⟩
        · exact mem_union_right _ (xS hv x hx v (hv.F₂sub x hx C hC hvC) hne).2
        · exact mem_union_right _ (mem_B'₂ hx hC
            (mem_kE_of (mem_insert_of_mem hu) (mem_insert_of_mem hv') huv))
  · intro f hf
    rcases mem_union.1 hf with hA | hB
    · obtain ⟨hA, hnH⟩ := mem_sdiff.1 hA
      obtain ⟨e, he, hfe⟩ := mem_biUnion.1 hA
      rcases kE_edge_cases hfe with rfl | ⟨y, hye, z, hz, hne, rfl⟩ | ⟨z, hz, z', hz', hne, rfl⟩
      · exact absurd (mem_image_of_mem _ he) hnH
      · obtain ⟨x, hxe, rfl⟩ := Sym2.mem_map.1 hye
        exact mem_union_right _ (φxZ hv he hxe hz hne).2
      · exact mem_union_left _ (ZZ hv he hz hz' hne).1
    · obtain ⟨x, hx, hxB⟩ := mem_biUnion.1 hB
      rcases mem_union.1 hxB with h₁ | h₂
      · obtain ⟨C, hC, hfC⟩ := mem_biUnion.1 h₁
        rcases kE_insert_cases hfC with ⟨v, hvC, hne, rfl⟩ | ⟨u, hu, v, hv', huv, rfl⟩
        · exact ((xF₁ hv x hx hC hvC).1 hne).1
        · exact mem_union_right _ (mem_B₁ hx hC
            (mem_kE_of (mem_insert_of_mem hu) (mem_insert_of_mem hv') huv))
      · obtain ⟨C, hC, hfC⟩ := mem_biUnion.1 h₂
        rcases kE_insert_cases hfC with ⟨v, hvC, hne, rfl⟩ | ⟨u, hu, v, hv', huv, rfl⟩
        · exact mem_union_right _ (φxS hv x hx v (hv.F₂sub x hx C hC hvC) hne).1
        · exact mem_union_right _ (mem_B₂ hx hC
            (mem_kE_of (mem_insert_of_mem hu) (mem_insert_of_mem hv') huv))

/-- Edges of `B` (and `B'`) meet a fresh vertex. -/
lemma B_fresh {f : Sym2 β} (hf : f ∈ D.B) : ∃ w ∈ f, D.Fresh w := by
  obtain ⟨x, hx, hxB⟩ := mem_biUnion.1 hf
  rcases mem_union.1 hxB with h₁ | h₂
  · obtain ⟨C, hC, hfC⟩ := mem_biUnion.1 h₁
    rcases kE_insert_cases hfC with ⟨v, hvC, -, rfl⟩ | ⟨u, hu, v, -, -, rfl⟩
    · exact ⟨v, Sym2.mem_mk_right _ _, fresh_of_F₁ hv hx hC hvC⟩
    · exact ⟨u, Sym2.mem_mk_left _ _, fresh_of_F₁ hv hx hC hu⟩
  · obtain ⟨C, hC, hfC⟩ := mem_biUnion.1 h₂
    rcases kE_insert_cases hfC with ⟨v, hvC, -, rfl⟩ | ⟨u, hu, v, -, -, rfl⟩
    · exact ⟨v, Sym2.mem_mk_right _ _, fresh_of_F₂ hv hx hC hvC⟩
    · exact ⟨u, Sym2.mem_mk_left _ _, fresh_of_F₂ hv hx hC hu⟩

lemma B'_fresh {f : Sym2 β} (hf : f ∈ D.B') : ∃ w ∈ f, D.Fresh w := by
  obtain ⟨x, hx, hxB⟩ := mem_biUnion.1 hf
  rcases mem_union.1 hxB with h₁ | h₂
  · obtain ⟨C, hC, hfC⟩ := mem_biUnion.1 h₁
    rcases kE_insert_cases hfC with ⟨v, hvC, -, rfl⟩ | ⟨u, hu, v, -, -, rfl⟩
    · exact ⟨v, Sym2.mem_mk_right _ _, fresh_of_F₁ hv hx hC hvC⟩
    · exact ⟨u, Sym2.mem_mk_left _ _, fresh_of_F₁ hv hx hC hu⟩
  · obtain ⟨C, hC, hfC⟩ := mem_biUnion.1 h₂
    rcases kE_insert_cases hfC with ⟨v, hvC, -, rfl⟩ | ⟨u, hu, v, -, -, rfl⟩
    · exact ⟨v, Sym2.mem_mk_right _ _, fresh_of_F₂ hv hx hC hvC⟩
    · exact ⟨u, Sym2.mem_mk_left _ _, fresh_of_F₂ hv hx hC hu⟩

lemma disjoint_T_H : Disjoint D.T D.H := by
  rw [Finset.disjoint_left]
  intro f hf hfH
  rcases mem_union.1 hf with hA | hB
  · exact (mem_sdiff.1 hA).2 hfH
  · obtain ⟨w, hw, hfr⟩ := B_fresh hv hB
    exact (notMem_H_of_fresh hfr hw).1 hfH

lemma disjoint_T_H' : Disjoint D.T D.H' := by
  rw [Finset.disjoint_left, T_eq hv]
  intro f hf hfH
  rcases mem_union.1 hf with hA | hB
  · exact (mem_sdiff.1 hA).2 hfH
  · obtain ⟨w, hw, hfr⟩ := B'_fresh hv hB
    exact (notMem_H_of_fresh hfr hw).2 hfH

lemma T_union_H : D.T ∪ D.H = D.A ∪ D.B := by
  have hHA : D.H ⊆ D.A := fun e he => mem_biUnion.2 ⟨e, he, by
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := fun h => hv.ndiag _ he (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
      exact mem_kE_of (mem_union_left _ (Sym2.mem_toFinset.2 (Sym2.mem_mk_left a b)))
        (mem_union_left _ (Sym2.mem_toFinset.2 (Sym2.mem_mk_right a b))) hab⟩
  ext f
  simp only [T, mem_union, mem_sdiff]
  constructor
  · rintro ((⟨h, -⟩ | h) | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl (hHA h)
  · rintro (h | h)
    · by_cases hH : f ∈ D.H
      · exact Or.inr hH
      · exact Or.inl (Or.inl ⟨h, hH⟩)
    · exact Or.inl (Or.inr h)

lemma T_union_H' : D.T ∪ D.H' = D.A' ∪ D.B' := by
  have hHA : D.H' ⊆ D.A' := by
    intro f hf
    obtain ⟨e, he, rfl⟩ := mem_image.1 hf
    refine mem_biUnion.2 ⟨e, he, ?_⟩
    have hnd := hv.ndiag' e he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk] at hnd ⊢
      have hab : D.φ a ≠ D.φ b := fun h => hnd (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
      exact mem_kE_of (mem_union_left _ (Sym2.mem_toFinset.2 (Sym2.mem_mk_left _ _)))
        (mem_union_left _ (Sym2.mem_toFinset.2 (Sym2.mem_mk_right _ _))) hab
  rw [T_eq hv]
  ext f
  simp only [mem_union, mem_sdiff]
  constructor
  · rintro ((⟨h, -⟩ | h) | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl (hHA h)
  · rintro (h | h)
    · by_cases hH : f ∈ D.H'
      · exact Or.inr hH
      · exact Or.inl (Or.inl ⟨h, hH⟩)
    · exact Or.inl (Or.inr h)

omit hv in
lemma fam_biUnion : D.fam.biUnion kE = D.A ∪ D.B := by
  ext f
  simp only [fam, A, B, mem_biUnion, mem_union, mem_image]
  constructor
  · rintro ⟨s, ⟨e, he, rfl⟩ | ⟨x, hx, ⟨C, hC, rfl⟩ | ⟨C, hC, rfl⟩⟩, hf⟩
    · exact Or.inl ⟨e, he, hf⟩
    · exact Or.inr ⟨x, hx, Or.inl ⟨C, hC, hf⟩⟩
    · exact Or.inr ⟨x, hx, Or.inr ⟨C, hC, hf⟩⟩
  · rintro (⟨e, he, hf⟩ | ⟨x, hx, ⟨C, hC, hf⟩ | ⟨C, hC, hf⟩⟩)
    · exact ⟨_, Or.inl ⟨e, he, rfl⟩, hf⟩
    · exact ⟨_, Or.inr ⟨x, hx, Or.inl ⟨C, hC, rfl⟩⟩, hf⟩
    · exact ⟨_, Or.inr ⟨x, hx, Or.inr ⟨C, hC, rfl⟩⟩, hf⟩

omit hv in
lemma fam'_biUnion : D.fam'.biUnion kE = D.A' ∪ D.B' := by
  ext f
  simp only [fam', A', B', mem_biUnion, mem_union, mem_image]
  constructor
  · rintro ⟨s, ⟨e, he, rfl⟩ | ⟨x, hx, ⟨C, hC, rfl⟩ | ⟨C, hC, rfl⟩⟩, hf⟩
    · exact Or.inl ⟨e, he, hf⟩
    · exact Or.inr ⟨x, hx, Or.inl ⟨C, hC, hf⟩⟩
    · exact Or.inr ⟨x, hx, Or.inr ⟨C, hC, hf⟩⟩
  · rintro (⟨e, he, hf⟩ | ⟨x, hx, ⟨C, hC, hf⟩ | ⟨C, hC, hf⟩⟩)
    · exact ⟨_, Or.inl ⟨e, he, rfl⟩, hf⟩
    · exact ⟨_, Or.inr ⟨x, hx, Or.inl ⟨C, hC, rfl⟩⟩, hf⟩
    · exact ⟨_, Or.inr ⟨x, hx, Or.inr ⟨C, hC, rfl⟩⟩, hf⟩

/-- **Claim 1 of Lemma 6.1 for `K_r`**: if the two families of cliques consist of `r`-sets with
pairwise edge-disjoint cliques, then `T` is an `(H, H')`-transformer: it is edge-disjoint from `H`
and `H'`, and `T ∪ H`, `T ∪ H'` have `K_r`-decompositions. -/
theorem transformer {r : ℕ} (h₁ : ∀ s ∈ D.fam, #s = r)
    (h₂ : ∀ s ∈ D.fam, ∀ t ∈ D.fam, s ≠ t → Disjoint (kE s) (kE t))
    (h₁' : ∀ s ∈ D.fam', #s = r)
    (h₂' : ∀ s ∈ D.fam', ∀ t ∈ D.fam', s ≠ t → Disjoint (kE s) (kE t)) :
    Disjoint D.T D.H ∧ Disjoint D.T D.H' ∧ IsKDecomp r (D.T ∪ D.H) D.fam ∧
      IsKDecomp r (D.T ∪ D.H') D.fam' :=
  ⟨disjoint_T_H hv, disjoint_T_H' hv, ⟨h₁, h₂, by rw [fam_biUnion, T_union_H hv]⟩,
    ⟨h₁', h₂', by rw [fam'_biUnion, T_union_H' hv]⟩⟩

end KTData

end BKLOTGen
