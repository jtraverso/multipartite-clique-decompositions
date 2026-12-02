/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.TransformerKr

/-!
# Transformers for `K_r`: the clique families from the structural conditions

The conditions (a)–(m) in the proof of Lemma 6.1 of Barber–Kühn–Lo–Osthus–Taylor (`SValid`):
`|Z e| = r - 2`, the sets `Z e` pairwise disjoint and disjoint from every `S x`, the `S x`
pairwise disjoint, the vertices of `H` and of `H' = φ(H)` disjoint, `φ` injective on edges,
`F₁ x` and `F₂ x` families of pairwise disjoint `(r-1)`-sets, cliques of `F₁ x` and `F₂ x`
sharing at most one vertex, and `Z x = ⋃_{x ∈ e} Z e` independent in `F₁ x` (a clique of `F₁ x`
contains at most one vertex of `Z x`). Under these conditions the two clique families of the
transformer consist of `r`-sets, any two of which share at most one vertex
(`KTData.transformer_of_SValid`).

Every clique is `A ∪ R` with an *apex* part `A` (vertices of `H` or `H'`: `e`, `φ(e)`, `{x}`,
`{φ x}`) and a *fresh* part `R` (`Z e` or a clique of `F₁ x`, `F₂ x`); two cliques share at most
one vertex as soon as `|A₁ ∩ A₂| + |R₁ ∩ R₂| ≤ 1` (`card_inter_le_one_of`).
-/

@[expose] public section

open Finset

namespace BKLOTGen

variable {β : Type*} [DecidableEq β]

lemma disjoint_kE_of_card_inter {s t : Finset β} (h : #(s ∩ t) ≤ 1) :
    Disjoint (kE s) (kE t) := by
  rw [Finset.disjoint_left]
  intro f hs ht
  obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_kE.1 hs
  obtain ⟨u', hu', v', hv', huv', he⟩ := mem_kE.1 ht
  have hu₂ : u ∈ t ∧ v ∈ t := by
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hu', hv'⟩
    · exact ⟨hv', hu'⟩
  have : #({u, v} : Finset β) ≤ #(s ∩ t) := card_le_card (by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_inter.2 ⟨hu, hu₂.1⟩
    · exact mem_inter.2 ⟨hv, hu₂.2⟩)
  rw [card_pair huv] at this
  omega

lemma card_inter_singleton_le (A : Finset β) (y : β) : #(A ∩ {y}) ≤ 1 :=
  (card_le_card inter_subset_right).trans (card_singleton y).le

lemma card_singleton_inter_le (A : Finset β) (y : β) : #({y} ∩ A) ≤ 1 :=
  (card_le_card inter_subset_left).trans (card_singleton y).le

lemma card_toFinset_inter_le {e e' : Sym2 β} (hne : e ≠ e') : #(e.toFinset ∩ e'.toFinset) ≤ 1 := by
  refine card_le_one.2 fun a ha b hb => ?_
  by_contra hab
  simp only [mem_inter, Sym2.mem_toFinset] at ha hb
  exact hne (((Sym2.mem_and_mem_iff hab).1 ⟨ha.1, hb.1⟩).trans
    ((Sym2.mem_and_mem_iff hab).1 ⟨ha.2, hb.2⟩).symm)

namespace KTData

variable (D : KTData β)

/-- A vertex of `H` or of `H'`. -/
def Apex (a : β) : Prop := ∃ e ∈ D.H, a ∈ e ∨ a ∈ e.map D.φ

/-- The structural conditions of Lemma 6.1 for `K_r`. -/
structure SValid (r : ℕ) : Prop extends D.Valid where
  Xsub : ∀ x ∈ D.X, ∃ e ∈ D.H, x ∈ e
  HH' : ∀ e ∈ D.H, ∀ e' ∈ D.H, ∀ v ∈ e, v ∉ e'.map D.φ
  φinj : ∀ e ∈ D.H, ∀ e' ∈ D.H, e.map D.φ = e'.map D.φ → e = e'
  Zcard : ∀ e ∈ D.H, #(D.Z e) = r - 2
  Zdisj : ∀ e ∈ D.H, ∀ e' ∈ D.H, e ≠ e' → Disjoint (D.Z e) (D.Z e')
  ZS : ∀ e ∈ D.H, ∀ x ∈ D.X, Disjoint (D.Z e) (D.S x)
  Sdisj : ∀ x ∈ D.X, ∀ y ∈ D.X, x ≠ y → Disjoint (D.S x) (D.S y)
  F₁card : ∀ x ∈ D.X, ∀ C ∈ D.F₁ x, #C = r - 1
  F₂card : ∀ x ∈ D.X, ∀ C ∈ D.F₂ x, #C = r - 1
  F₁match : ∀ x ∈ D.X, ∀ C ∈ D.F₁ x, ∀ C' ∈ D.F₁ x, C ≠ C' → Disjoint C C'
  F₂match : ∀ x ∈ D.X, ∀ C ∈ D.F₂ x, ∀ C' ∈ D.F₂ x, C ≠ C' → Disjoint C C'
  F₁₂ : ∀ x ∈ D.X, ∀ C ∈ D.F₁ x, ∀ C' ∈ D.F₂ x, #(C ∩ C') ≤ 1
  Zindep : ∀ x ∈ D.X, ∀ C ∈ D.F₁ x, ∀ e ∈ D.H, ∀ e' ∈ D.H, x ∈ e → x ∈ e' →
    ∀ z ∈ D.Z e, ∀ z' ∈ D.Z e', z ∈ C → z' ∈ C → z = z'

variable {D} {r : ℕ} (hs : D.SValid r)
include hs

lemma disj_AR {A R : Finset β} (hA : ∀ a ∈ A, D.Apex a) (hR : ∀ w ∈ R, D.Fresh w) :
    Disjoint A R := by
  rw [Finset.disjoint_left]
  intro a ha haR
  obtain ⟨e, he, h⟩ := hA a ha
  rcases h with h | h
  · exact (hR a haR e he).1 h
  · exact (hR a haR e he).2 h

lemma card_inter_le_one_of {A₁ R₁ A₂ R₂ : Finset β} (hA₁ : ∀ a ∈ A₁, D.Apex a)
    (hR₁ : ∀ w ∈ R₁, D.Fresh w) (hA₂ : ∀ a ∈ A₂, D.Apex a) (hR₂ : ∀ w ∈ R₂, D.Fresh w)
    (h : #(A₁ ∩ A₂) + #(R₁ ∩ R₂) ≤ 1) : #((A₁ ∪ R₁) ∩ (A₂ ∪ R₂)) ≤ 1 := by
  have d₁ := disj_AR hs hA₁ hR₂
  have d₂ := disj_AR hs hA₂ hR₁
  have hsub : (A₁ ∪ R₁) ∩ (A₂ ∪ R₂) ⊆ (A₁ ∩ A₂) ∪ (R₁ ∩ R₂) := by
    intro v hv
    simp only [mem_inter, mem_union] at hv ⊢
    obtain ⟨h1 | h1, h2 | h2⟩ := hv
    · exact Or.inl ⟨h1, h2⟩
    · exact absurd h2 (Finset.disjoint_left.1 d₁ h1)
    · exact absurd h1 (Finset.disjoint_left.1 d₂ h2)
    · exact Or.inr ⟨h1, h2⟩
  exact (card_le_card hsub).trans ((card_union_le _ _).trans h)

/-! ### Apex and fresh parts -/

omit hs in
lemma apex_e {e : Sym2 β} (he : e ∈ D.H) : ∀ a ∈ e.toFinset, D.Apex a :=
  fun a ha => ⟨e, he, Or.inl (Sym2.mem_toFinset.1 ha)⟩

omit hs in
lemma apex_φe {e : Sym2 β} (he : e ∈ D.H) : ∀ a ∈ (e.map D.φ).toFinset, D.Apex a :=
  fun a ha => ⟨e, he, Or.inr (Sym2.mem_toFinset.1 ha)⟩

lemma apex_x {x : β} (hx : x ∈ D.X) : ∀ a ∈ ({x} : Finset β), D.Apex a := by
  intro a ha
  rw [mem_singleton] at ha
  subst ha
  obtain ⟨e, he, hxe⟩ := hs.Xsub a hx
  exact ⟨e, he, Or.inl hxe⟩

lemma apex_φx {x : β} (hx : x ∈ D.X) : ∀ a ∈ ({D.φ x} : Finset β), D.Apex a := by
  intro a ha
  rw [mem_singleton] at ha
  subst ha
  obtain ⟨e, he, hxe⟩ := hs.Xsub x hx
  exact ⟨e, he, Or.inr (Sym2.mem_map.2 ⟨x, hxe, rfl⟩)⟩

lemma rest_Z {e : Sym2 β} (he : e ∈ D.H) : ∀ w ∈ D.Z e, D.Fresh w :=
  fun w hw => hs.Zfresh e he w hw

lemma rest_F₁ {x : β} (hx : x ∈ D.X) {C : Finset β} (hC : C ∈ D.F₁ x) : ∀ w ∈ C, D.Fresh w :=
  fun w hw => fresh_of_F₁ hs.toValid hx hC hw

lemma rest_F₂ {x : β} (hx : x ∈ D.X) {C : Finset β} (hC : C ∈ D.F₂ x) : ∀ w ∈ C, D.Fresh w :=
  fun w hw => fresh_of_F₂ hs.toValid hx hC hw

/-! ### Intersections of apex parts -/

lemma A_e_φx {e : Sym2 β} (he : e ∈ D.H) {x : β} (hx : x ∈ D.X) :
    #(e.toFinset ∩ {D.φ x}) = 0 := by
  rw [card_eq_zero, ← disjoint_iff_inter_eq_empty, Finset.disjoint_left]
  intro a ha ha'
  rw [mem_singleton] at ha'
  subst ha'
  obtain ⟨e', he', hxe'⟩ := hs.Xsub x hx
  exact hs.HH' e he e' he' _ (Sym2.mem_toFinset.1 ha) (Sym2.mem_map.2 ⟨x, hxe', rfl⟩)

lemma A_φe_x {e : Sym2 β} (he : e ∈ D.H) {x : β} (hx : x ∈ D.X) :
    #((e.map D.φ).toFinset ∩ {x}) = 0 := by
  rw [card_eq_zero, ← disjoint_iff_inter_eq_empty, Finset.disjoint_left]
  intro a ha ha'
  rw [mem_singleton] at ha'
  subst ha'
  obtain ⟨e', he', hxe'⟩ := hs.Xsub a hx
  exact hs.HH' e' he' e he _ hxe' (Sym2.mem_toFinset.1 ha)

lemma A_x_φy {x y : β} (hx : x ∈ D.X) (hy : y ∈ D.X) : #(({x} : Finset β) ∩ {D.φ y}) = 0 := by
  rw [card_eq_zero, ← disjoint_iff_inter_eq_empty, Finset.disjoint_singleton]
  intro h
  obtain ⟨e, he, hxe⟩ := hs.Xsub x hx
  obtain ⟨e', he', hye'⟩ := hs.Xsub y hy
  exact hs.HH' e he e' he' x hxe (h ▸ Sym2.mem_map.2 ⟨y, hye', rfl⟩)

omit hs in
lemma A_xy {x y : β} (hxy : x ≠ y) : #(({x} : Finset β) ∩ {y}) = 0 := by
  rw [card_eq_zero, ← disjoint_iff_inter_eq_empty, Finset.disjoint_singleton]
  exact hxy

lemma A_φxφy {x y : β} (hxy : x ≠ y) (h : ∃ e ∈ D.H, x ∈ e ∧ y ∈ e) :
    #(({D.φ x} : Finset β) ∩ {D.φ y}) = 0 := by
  rw [card_eq_zero, ← disjoint_iff_inter_eq_empty, Finset.disjoint_singleton]
  obtain ⟨e, he, hxe, hye⟩ := h
  have he' : e = s(x, y) := (Sym2.mem_and_mem_iff hxy).1 ⟨hxe, hye⟩
  intro hφ
  apply hs.ndiag' e he
  rw [he', Sym2.map_mk, hφ]
  exact Sym2.mk_isDiag_iff.2 rfl

/-! ### Intersections of fresh parts -/

lemma R_ZZ {e e' : Sym2 β} (he : e ∈ D.H) (he' : e' ∈ D.H) (hne : e ≠ e') :
    #(D.Z e ∩ D.Z e') = 0 := by
  rw [card_eq_zero, ← disjoint_iff_inter_eq_empty]
  exact hs.Zdisj e he e' he' hne

/-- A vertex of a clique of `F₁ x` lying in `Z e` forces `x ∈ e`. -/
lemma F₁_Z {x : β} (hx : x ∈ D.X) {C : Finset β} (hC : C ∈ D.F₁ x) {e : Sym2 β} (he : e ∈ D.H)
    {z : β} (hzC : z ∈ C) (hz : z ∈ D.Z e) : x ∈ e := by
  rcases hs.F₁sub x hx C hC z hzC with hS | ⟨e', he', hxe', hz'⟩
  · exact absurd hS (Finset.disjoint_left.1 (hs.ZS e he x hx) hz)
  · by_cases h : e = e'
    · rw [h]; exact hxe'
    · exact absurd hz' (Finset.disjoint_left.1 (hs.Zdisj e he e' he' h) hz)

lemma R_ZC₁ {e : Sym2 β} (he : e ∈ D.H) {x : β} (hx : x ∈ D.X) {C : Finset β}
    (hC : C ∈ D.F₁ x) : #(D.Z e ∩ C) ≤ 1 := by
  refine card_le_one.2 fun a ha b hb => ?_
  rw [mem_inter] at ha hb
  have hxe := F₁_Z hs hx hC he ha.2 ha.1
  exact hs.Zindep x hx C hC e he e he hxe hxe a ha.1 b hb.1 ha.2 hb.2

lemma R_ZC₂ {e : Sym2 β} (he : e ∈ D.H) {x : β} (hx : x ∈ D.X) {C : Finset β}
    (hC : C ∈ D.F₂ x) : #(D.Z e ∩ C) = 0 := by
  rw [card_eq_zero, ← disjoint_iff_inter_eq_empty, Finset.disjoint_left]
  intro a ha haC
  exact Finset.disjoint_left.1 (hs.ZS e he x hx) ha (hs.F₂sub x hx C hC haC)

lemma R_same₁ {x : β} (hx : x ∈ D.X) {C C' : Finset β} (hC : C ∈ D.F₁ x) (hC' : C' ∈ D.F₁ x)
    (hne : C ≠ C') : #(C ∩ C') = 0 := by
  rw [card_eq_zero, ← disjoint_iff_inter_eq_empty]
  exact hs.F₁match x hx C hC C' hC' hne

lemma R_same₂ {x : β} (hx : x ∈ D.X) {C C' : Finset β} (hC : C ∈ D.F₂ x) (hC' : C' ∈ D.F₂ x)
    (hne : C ≠ C') : #(C ∩ C') = 0 := by
  rw [card_eq_zero, ← disjoint_iff_inter_eq_empty]
  exact hs.F₂match x hx C hC C' hC' hne

lemma R_C₂C₂ {x y : β} (hx : x ∈ D.X) (hy : y ∈ D.X) (hxy : x ≠ y) {C C' : Finset β}
    (hC : C ∈ D.F₂ x) (hC' : C' ∈ D.F₂ y) : #(C ∩ C') = 0 := by
  rw [card_eq_zero, ← disjoint_iff_inter_eq_empty, Finset.disjoint_left]
  intro a ha ha'
  exact Finset.disjoint_left.1 (hs.Sdisj x hx y hy hxy) (hs.F₂sub x hx C hC ha)
    (hs.F₂sub y hy C' hC' ha')

lemma R_C₁C₂ {x y : β} (hx : x ∈ D.X) (hy : y ∈ D.X) {C C' : Finset β}
    (hC : C ∈ D.F₁ x) (hC' : C' ∈ D.F₂ y) : #(C ∩ C') ≤ 1 := by
  by_cases hxy : x = y
  · subst hxy; exact hs.F₁₂ x hx C hC C' hC'
  · refine le_of_eq_of_le ?_ zero_le_one
    rw [card_eq_zero, ← disjoint_iff_inter_eq_empty, Finset.disjoint_left]
    intro a ha ha'
    have haS := hs.F₂sub y hy C' hC' ha'
    rcases hs.F₁sub x hx C hC a ha with hS | ⟨e, he, -, hz⟩
    · exact Finset.disjoint_left.1 (hs.Sdisj x hx y hy hxy) hS haS
    · exact Finset.disjoint_left.1 (hs.ZS e he y hy) hz haS

lemma R_C₁C₁ {x y : β} (hx : x ∈ D.X) (hy : y ∈ D.X) (hxy : x ≠ y) {C C' : Finset β}
    (hC : C ∈ D.F₁ x) (hC' : C' ∈ D.F₁ y) :
    #(C ∩ C') ≤ 1 ∧ (#(C ∩ C') ≠ 0 → ∃ e ∈ D.H, x ∈ e ∧ y ∈ e) := by
  -- a common vertex lies in some `Z e` with `x, y ∈ e`
  have key : ∀ a ∈ C ∩ C', ∃ e ∈ D.H, a ∈ D.Z e ∧ x ∈ e ∧ y ∈ e := by
    intro a ha
    rw [mem_inter] at ha
    rcases hs.F₁sub x hx C hC a ha.1 with hS | ⟨e, he, hxe, hz⟩
    · exfalso
      rcases hs.F₁sub y hy C' hC' a ha.2 with hS' | ⟨e', he', -, hz'⟩
      · exact Finset.disjoint_left.1 (hs.Sdisj x hx y hy hxy) hS hS'
      · exact Finset.disjoint_left.1 (hs.ZS e' he' x hx) hz' hS
    · exact ⟨e, he, hz, hxe, F₁_Z hs hy hC' he ha.2 hz⟩
  refine ⟨card_le_one.2 fun a ha b hb => ?_, fun h => ?_⟩
  · obtain ⟨e, he, hz, hxe, -⟩ := key a ha
    obtain ⟨e', he', hz', hxe', -⟩ := key b hb
    exact hs.Zindep x hx C hC e he e' he' hxe hxe' a hz b hz' (mem_inter.1 ha).1
      (mem_inter.1 hb).1
  · obtain ⟨a, ha⟩ := card_pos.1 (Nat.pos_of_ne_zero h)
    obtain ⟨e, he, -, hxe, hye⟩ := key a ha
    exact ⟨e, he, hxe, hye⟩

/-! ### Sizes -/

lemma card_P {e : Sym2 β} (he : e ∈ D.H) (hr : 2 ≤ r) : #(e.toFinset ∪ D.Z e) = r := by
  rw [card_union_of_disjoint (disj_AR hs (apex_e he) (rest_Z hs he)),
    Sym2.card_toFinset_of_not_isDiag e (hs.ndiag e he), hs.Zcard e he]
  omega

lemma card_P' {e : Sym2 β} (he : e ∈ D.H) (hr : 2 ≤ r) :
    #((e.map D.φ).toFinset ∪ D.Z e) = r := by
  rw [card_union_of_disjoint (disj_AR hs (apex_φe he) (rest_Z hs he)),
    Sym2.card_toFinset_of_not_isDiag _ (hs.ndiag' e he), hs.Zcard e he]
  omega

lemma card_Q {x : β} (hx : x ∈ D.X) {C : Finset β} (hC : C ∈ D.F₁ x) (hr : 2 ≤ r) :
    #({D.φ x} ∪ C) = r ∧ #({x} ∪ C) = r := by
  constructor
  · rw [card_union_of_disjoint (disj_AR hs (apex_φx hs hx) (rest_F₁ hs hx hC)),
      card_singleton, hs.F₁card x hx C hC]
    omega
  · rw [card_union_of_disjoint (disj_AR hs (apex_x hs hx) (rest_F₁ hs hx hC)),
      card_singleton, hs.F₁card x hx C hC]
    omega

lemma card_R {x : β} (hx : x ∈ D.X) {C : Finset β} (hC : C ∈ D.F₂ x) (hr : 2 ≤ r) :
    #({D.φ x} ∪ C) = r ∧ #({x} ∪ C) = r := by
  constructor
  · rw [card_union_of_disjoint (disj_AR hs (apex_φx hs hx) (rest_F₂ hs hx hC)),
      card_singleton, hs.F₂card x hx C hC]
    omega
  · rw [card_union_of_disjoint (disj_AR hs (apex_x hs hx) (rest_F₂ hs hx hC)),
      card_singleton, hs.F₂card x hx C hC]
    omega

omit hs in
lemma fam_cases {s : Finset β} (h : s ∈ D.fam) :
    (∃ e ∈ D.H, s = e.toFinset ∪ D.Z e) ∨ (∃ x ∈ D.X, ∃ C ∈ D.F₁ x, s = {D.φ x} ∪ C) ∨
      ∃ x ∈ D.X, ∃ C ∈ D.F₂ x, s = {x} ∪ C := by
  rcases mem_union.1 h with h | h
  · obtain ⟨e, he, rfl⟩ := mem_image.1 h
    exact Or.inl ⟨e, he, rfl⟩
  · obtain ⟨x, hx, h⟩ := mem_biUnion.1 h
    rcases mem_union.1 h with h | h
    · obtain ⟨C, hC, rfl⟩ := mem_image.1 h
      exact Or.inr (Or.inl ⟨x, hx, C, hC, insert_eq _ _⟩)
    · obtain ⟨C, hC, rfl⟩ := mem_image.1 h
      exact Or.inr (Or.inr ⟨x, hx, C, hC, insert_eq _ _⟩)

omit hs in
lemma fam'_cases {s : Finset β} (h : s ∈ D.fam') :
    (∃ e ∈ D.H, s = (e.map D.φ).toFinset ∪ D.Z e) ∨ (∃ x ∈ D.X, ∃ C ∈ D.F₁ x, s = {x} ∪ C) ∨
      ∃ x ∈ D.X, ∃ C ∈ D.F₂ x, s = {D.φ x} ∪ C := by
  rcases mem_union.1 h with h | h
  · obtain ⟨e, he, rfl⟩ := mem_image.1 h
    exact Or.inl ⟨e, he, rfl⟩
  · obtain ⟨x, hx, h⟩ := mem_biUnion.1 h
    rcases mem_union.1 h with h | h
    · obtain ⟨C, hC, rfl⟩ := mem_image.1 h
      exact Or.inr (Or.inl ⟨x, hx, C, hC, insert_eq _ _⟩)
    · obtain ⟨C, hC, rfl⟩ := mem_image.1 h
      exact Or.inr (Or.inr ⟨x, hx, C, hC, insert_eq _ _⟩)

/-- Two distinct cliques of `fam` share at most one vertex. -/
lemma fam_inter (s : Finset β) (hs₁ : s ∈ D.fam) (t : Finset β) (ht₁ : t ∈ D.fam) (hst : s ≠ t) :
    #(s ∩ t) ≤ 1 := by
  rcases fam_cases hs₁ with ⟨e, he, rfl⟩ | ⟨x, hx, C, hC, rfl⟩ | ⟨x, hx, C, hC, rfl⟩ <;>
    rcases fam_cases ht₁ with ⟨e', he', rfl⟩ | ⟨y, hy, C', hC', rfl⟩ | ⟨y, hy, C', hC', rfl⟩
  · have hne : e ≠ e' := fun h => hst (by rw [h])
    refine card_inter_le_one_of hs (apex_e he) (rest_Z hs he) (apex_e he') (rest_Z hs he') ?_
    have := card_toFinset_inter_le hne; have := R_ZZ hs he he' hne; omega
  · refine card_inter_le_one_of hs (apex_e he) (rest_Z hs he) (apex_φx hs hy)
      (rest_F₁ hs hy hC') ?_
    have := A_e_φx hs he hy; have := R_ZC₁ hs he hy hC'; omega
  · refine card_inter_le_one_of hs (apex_e he) (rest_Z hs he) (apex_x hs hy)
      (rest_F₂ hs hy hC') ?_
    have := card_inter_singleton_le e.toFinset y; have := R_ZC₂ hs he hy hC'; omega
  · refine card_inter_le_one_of hs (apex_φx hs hx) (rest_F₁ hs hx hC) (apex_e he')
      (rest_Z hs he') ?_
    have := A_e_φx hs he' hx; have := R_ZC₁ hs he' hx hC
    rw [inter_comm {D.φ x}, inter_comm C]; omega
  · by_cases hxy : x = y
    · subst hxy
      have hne : C ≠ C' := fun h => hst (by rw [h])
      refine card_inter_le_one_of hs (apex_φx hs hx) (rest_F₁ hs hx hC) (apex_φx hs hy)
        (rest_F₁ hs hy hC') ?_
      have := card_singleton_inter_le ({D.φ x} : Finset β) (D.φ x)
      have := R_same₁ hs hx hC hC' hne; omega
    · refine card_inter_le_one_of hs (apex_φx hs hx) (rest_F₁ hs hx hC) (apex_φx hs hy)
        (rest_F₁ hs hy hC') ?_
      obtain ⟨h1, h2⟩ := R_C₁C₁ hs hx hy hxy hC hC'
      by_cases h0 : #(C ∩ C') = 0
      · have := card_singleton_inter_le ({D.φ y} : Finset β) (D.φ x); omega
      · have := A_φxφy hs hxy (h2 h0); omega
  · refine card_inter_le_one_of hs (apex_φx hs hx) (rest_F₁ hs hx hC) (apex_x hs hy)
      (rest_F₂ hs hy hC') ?_
    have := A_x_φy hs hy hx; have := R_C₁C₂ hs hx hy hC hC'
    rw [inter_comm {D.φ x}]; omega
  · refine card_inter_le_one_of hs (apex_x hs hx) (rest_F₂ hs hx hC) (apex_e he')
      (rest_Z hs he') ?_
    have := card_singleton_inter_le e'.toFinset x; have := R_ZC₂ hs he' hx hC
    rw [inter_comm C]; omega
  · refine card_inter_le_one_of hs (apex_x hs hx) (rest_F₂ hs hx hC) (apex_φx hs hy)
      (rest_F₁ hs hy hC') ?_
    have := A_x_φy hs hx hy; have := R_C₁C₂ hs hy hx hC' hC
    rw [inter_comm C]; omega
  · by_cases hxy : x = y
    · subst hxy
      have hne : C ≠ C' := fun h => hst (by rw [h])
      refine card_inter_le_one_of hs (apex_x hs hx) (rest_F₂ hs hx hC) (apex_x hs hy)
        (rest_F₂ hs hy hC') ?_
      have := card_singleton_inter_le ({x} : Finset β) x
      have := R_same₂ hs hx hC hC' hne; omega
    · refine card_inter_le_one_of hs (apex_x hs hx) (rest_F₂ hs hx hC) (apex_x hs hy)
        (rest_F₂ hs hy hC') ?_
      have := A_xy hxy; have := R_C₂C₂ hs hx hy hxy hC hC'; omega

/-- Two distinct cliques of `fam'` share at most one vertex. -/
lemma fam'_inter (s : Finset β) (hs₁ : s ∈ D.fam') (t : Finset β) (ht₁ : t ∈ D.fam')
    (hst : s ≠ t) : #(s ∩ t) ≤ 1 := by
  rcases fam'_cases hs₁ with ⟨e, he, rfl⟩ | ⟨x, hx, C, hC, rfl⟩ | ⟨x, hx, C, hC, rfl⟩ <;>
    rcases fam'_cases ht₁ with ⟨e', he', rfl⟩ | ⟨y, hy, C', hC', rfl⟩ | ⟨y, hy, C', hC', rfl⟩
  · have hne : e ≠ e' := fun h => hst (by rw [h])
    have hne' : e.map D.φ ≠ e'.map D.φ := fun h => hne (hs.φinj e he e' he' h)
    refine card_inter_le_one_of hs (apex_φe he) (rest_Z hs he) (apex_φe he')
      (rest_Z hs he') ?_
    have := card_toFinset_inter_le hne'; have := R_ZZ hs he he' hne; omega
  · refine card_inter_le_one_of hs (apex_φe he) (rest_Z hs he) (apex_x hs hy)
      (rest_F₁ hs hy hC') ?_
    have := A_φe_x hs he hy; have := R_ZC₁ hs he hy hC'; omega
  · refine card_inter_le_one_of hs (apex_φe he) (rest_Z hs he) (apex_φx hs hy)
      (rest_F₂ hs hy hC') ?_
    have := card_inter_singleton_le (e.map D.φ).toFinset (D.φ y)
    have := R_ZC₂ hs he hy hC'; omega
  · refine card_inter_le_one_of hs (apex_x hs hx) (rest_F₁ hs hx hC) (apex_φe he')
      (rest_Z hs he') ?_
    have := A_φe_x hs he' hx; have := R_ZC₁ hs he' hx hC
    rw [inter_comm {x}, inter_comm C]; omega
  · by_cases hxy : x = y
    · subst hxy
      have hne : C ≠ C' := fun h => hst (by rw [h])
      refine card_inter_le_one_of hs (apex_x hs hx) (rest_F₁ hs hx hC) (apex_x hs hy)
        (rest_F₁ hs hy hC') ?_
      have := card_singleton_inter_le ({x} : Finset β) x
      have := R_same₁ hs hx hC hC' hne; omega
    · refine card_inter_le_one_of hs (apex_x hs hx) (rest_F₁ hs hx hC) (apex_x hs hy)
        (rest_F₁ hs hy hC') ?_
      have := A_xy hxy; have := (R_C₁C₁ hs hx hy hxy hC hC').1; omega
  · refine card_inter_le_one_of hs (apex_x hs hx) (rest_F₁ hs hx hC) (apex_φx hs hy)
      (rest_F₂ hs hy hC') ?_
    have := A_x_φy hs hx hy; have := R_C₁C₂ hs hx hy hC hC'; omega
  · refine card_inter_le_one_of hs (apex_φx hs hx) (rest_F₂ hs hx hC) (apex_φe he')
      (rest_Z hs he') ?_
    have := card_singleton_inter_le (e'.map D.φ).toFinset (D.φ x)
    have := R_ZC₂ hs he' hx hC
    rw [inter_comm C]; omega
  · refine card_inter_le_one_of hs (apex_φx hs hx) (rest_F₂ hs hx hC) (apex_x hs hy)
      (rest_F₁ hs hy hC') ?_
    have := A_x_φy hs hy hx; have := R_C₁C₂ hs hy hx hC' hC
    rw [inter_comm {D.φ x}, inter_comm C]; omega
  · by_cases hxy : x = y
    · subst hxy
      have hne : C ≠ C' := fun h => hst (by rw [h])
      refine card_inter_le_one_of hs (apex_φx hs hx) (rest_F₂ hs hx hC) (apex_φx hs hy)
        (rest_F₂ hs hy hC') ?_
      have := card_singleton_inter_le ({D.φ x} : Finset β) (D.φ x)
      have := R_same₂ hs hx hC hC' hne; omega
    · refine card_inter_le_one_of hs (apex_φx hs hx) (rest_F₂ hs hx hC) (apex_φx hs hy)
        (rest_F₂ hs hy hC') ?_
      have := card_singleton_inter_le ({D.φ y} : Finset β) (D.φ x)
      have := R_C₂C₂ hs hx hy hxy hC hC'; omega

/-- **Lemma 6.1, Claim 1 for `K_r`** (with the structural conditions (a)–(m)): `T` is an
`(H, H')`-transformer. -/
theorem transformer_of_SValid (hr : 2 ≤ r) :
    Disjoint D.T D.H ∧ Disjoint D.T D.H' ∧ IsKDecomp r (D.T ∪ D.H) D.fam ∧
      IsKDecomp r (D.T ∪ D.H') D.fam' := by
  refine transformer hs.toValid ?_ ?_ ?_ ?_
  · intro s h
    rcases fam_cases h with ⟨e, he, rfl⟩ | ⟨x, hx, C, hC, rfl⟩ | ⟨x, hx, C, hC, rfl⟩
    · exact card_P hs he hr
    · exact (card_Q hs hx hC hr).1
    · exact (card_R hs hx hC hr).2
  · exact fun s h t h' hst => disjoint_kE_of_card_inter (fam_inter hs s h t h' hst)
  · intro s h
    rcases fam'_cases h with ⟨e, he, rfl⟩ | ⟨x, hx, C, hC, rfl⟩ | ⟨x, hx, C, hC, rfl⟩
    · exact card_P' hs he hr
    · exact (card_Q hs hx hC hr).2
    · exact (card_R hs hx hC hr).1
  · exact fun s h t h' hst => disjoint_kE_of_card_inter (fam'_inter hs s h t h' hst)

end KTData

end BKLOTGen
