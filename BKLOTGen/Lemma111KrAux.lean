/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.Lemma81Kr
public import BKLOTGen.Cor94Kr
public import BKLOTGen.VortexCor75Kr
public import BKLOTGen.VortexCor75Exists
public import BKLOTGen.Balance101Kr
public import BKLOTGen.Defs
public import BKLOT.Lemma111
public import BKLOT.Restrict

/-!
# Tools for Lemma 11.1 for `K_r`

* An `nc`-partite edge set with a `K_nc`-decomposition is balanced: every vertex has equally many
  neighbours in every other class (`dg_cls_univ_of_hasKDecomp`).
* Degrees into the classes of the whole vertex set are sums over the parts of a partition
  (`dg_cls_univ_sumK`, `card_cls_univ_sumK`), and degrees into a set are at most the sum over its
  classes (`dg_P_le_sumK`, `codeg_P_le_sumK`), for `part : V → Fin nc`.
* `K_r`-decompositions lift from a subtype (`HasKDecomp.liftK`) and give clique decompositions of
  a graph (`isCliqueDecomp_of_hasKDecomp`).
* `assemble111K`: the final decomposition of Lemma 11.1 (the graphs `g3`, `g5`, `g6` of the
  `r = 3` entry are class-free and used from there).
-/

@[expose] public section

open Finset

namespace BKLOTGen

open ResKr

variable {V : Type*} [Fintype V] [DecidableEq V] {nc : ℕ}

set_option linter.unusedSectionVars false

/-- The edges at `v` of a clique `s ∋ v` with one vertex in each of the `nc` classes. -/
theorem dg_kE_cls (part : V → Fin nc) {s : Finset V} (hs : #s = nc)
    (h3 : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → part x ≠ part y) {v : V} (hv : v ∈ s) {j : Fin nc}
    (hj : j ≠ part v) : BKLOT.dg (kE s) v (Vortex.cls part univ j) = 1 := by
  have hinj : Set.InjOn part s := fun x hx y hy hxy => by
    by_contra h
    exact h3 x hx y hy h hxy
  have himg : s.image part = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn hinj, hs, Fintype.card_fin]
  have hjm : j ∈ s.image part := by rw [himg]; exact mem_univ j
  obtain ⟨w, hw, hwj⟩ := mem_image.1 hjm
  unfold BKLOT.dg
  rw [card_eq_one]
  refine ⟨w, ?_⟩
  ext z
  simp only [BKLOT.mem_nbIn, Vortex.cls, mem_filter, mem_univ, true_and, mem_kE_mk,
    mem_singleton]
  constructor
  · rintro ⟨hz, -, hzs, -⟩
    exact hinj hzs hw (hz.trans hwj.symm)
  · rintro rfl
    exact ⟨hwj, hv, hw, fun h => hj (by rw [h, hwj])⟩

theorem dg_kE_of_not_mem {s : Finset V} {v : V} (hv : v ∉ s) (T : Finset V) :
    BKLOT.dg (kE s) v T = 0 := by
  unfold BKLOT.dg BKLOT.nbIn
  rw [card_eq_zero, filter_eq_empty_iff]
  intro w _ h
  exact hv (mem_kE_mk.1 h).1

/-- **An `nc`-partite edge set with a `K_nc`-decomposition is balanced.** -/
theorem dg_cls_univ_of_hasKDecomp (part : V → Fin nc) {X : Finset (Sym2 V)}
    (h : HasKDecomp nc X) (hX3 : ∀ x y, s(x, y) ∈ X → part x ≠ part y) (v : V) {j j' : Fin nc}
    (hj : j ≠ part v) (hj' : j' ≠ part v) :
    BKLOT.dg X v (Vortex.cls part univ j) = BKLOT.dg X v (Vortex.cls part univ j') := by
  obtain ⟨D, hD3, hDd, rfl⟩ := h
  have hsum : ∀ T : Finset V, BKLOT.dg (D.biUnion kE) v T = ∑ t ∈ D, BKLOT.dg (kE t) v T := by
    intro T
    unfold BKLOT.dg
    have : BKLOT.nbIn (D.biUnion kE) v T = D.biUnion fun t => BKLOT.nbIn (kE t) v T := by
      ext z; simp only [BKLOT.mem_nbIn, mem_biUnion]; tauto
    rw [this, card_biUnion]
    intro s hs t ht hst
    refine disjoint_left.2 fun z h1 h2 => ?_
    exact disjoint_left.1 (hDd s hs t ht hst) (BKLOT.mem_nbIn.1 h1).2 (BKLOT.mem_nbIn.1 h2).2
  have h3 : ∀ t ∈ D, ∀ x ∈ t, ∀ y ∈ t, x ≠ y → part x ≠ part y := fun t ht x hx y hy hxy =>
    hX3 x y (mem_biUnion.2 ⟨t, ht, mem_kE_of hx hy hxy⟩)
  rw [hsum, hsum]
  refine sum_congr rfl fun t ht => ?_
  by_cases hv : v ∈ t
  · rw [dg_kE_cls part (hD3 t ht) (h3 t ht) hv hj, dg_kE_cls part (hD3 t ht) (h3 t ht) hv hj']
  · rw [dg_kE_of_not_mem hv, dg_kE_of_not_mem hv]

section Cells

variable {P : ℕ → Finset V} {k : ℕ}

theorem cls_univ_eq_biUnionK (part : V → Fin nc) (hcov : ∀ v, ∃ i < k, v ∈ P i) (j : Fin nc) :
    Vortex.cls part univ j = (range k).biUnion fun i => Vortex.cls part (P i) j := by
  ext v
  simp only [Vortex.cls, mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
  constructor
  · intro hv
    obtain ⟨i, hi, hvi⟩ := hcov v
    exact ⟨i, hi, hvi, hv⟩
  · rintro ⟨i, -, -, hv⟩; exact hv

theorem dg_cls_univ_sumK (part : V → Fin nc) (hcov : ∀ v, ∃ i < k, v ∈ P i)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i')) (X : Finset (Sym2 V)) (v : V)
    (j : Fin nc) : BKLOT.dg X v (Vortex.cls part univ j) =
      ∑ i ∈ range k, BKLOT.dg X v (Vortex.cls part (P i) j) := by
  rw [cls_univ_eq_biUnionK part hcov j]
  unfold BKLOT.dg
  have : BKLOT.nbIn X v ((range k).biUnion fun i => Vortex.cls part (P i) j) =
      (range k).biUnion fun i => BKLOT.nbIn X v (Vortex.cls part (P i) j) := by
    ext z; simp only [BKLOT.mem_nbIn, mem_biUnion]; tauto
  rw [this, card_biUnion]
  intro a ha b hb hab
  refine disjoint_left.2 fun z h1 h2 => ?_
  exact disjoint_left.1 (hdisjP a (mem_range.1 ha) b (mem_range.1 hb) hab)
    (Vortex.cls_subset _ _ _ (BKLOT.mem_nbIn.1 h1).1)
    (Vortex.cls_subset _ _ _ (BKLOT.mem_nbIn.1 h2).1)

theorem card_cls_univ_sumK (part : V → Fin nc) (hcov : ∀ v, ∃ i < k, v ∈ P i)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i')) (j : Fin nc) :
    #(Vortex.cls part univ j) = ∑ i ∈ range k, #(Vortex.cls part (P i) j) := by
  rw [cls_univ_eq_biUnionK part hcov j, card_biUnion]
  intro a ha b hb hab
  exact disjoint_left.2 fun z h1 h2 => disjoint_left.1
    (hdisjP a (mem_range.1 ha) b (mem_range.1 hb) hab) (Vortex.cls_subset _ _ _ h1)
    (Vortex.cls_subset _ _ _ h2)

end Cells

theorem P_eq_biUnion_clsK (part : V → Fin nc) (S : Finset V) :
    S = (univ : Finset (Fin nc)).biUnion fun j => Vortex.cls part S j := by
  ext v
  simp only [Vortex.cls, mem_biUnion, mem_univ, mem_filter, true_and]
  exact ⟨fun h => ⟨part v, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

theorem dg_P_le_sumK (part : V → Fin nc) (X : Finset (Sym2 V)) (v : V) (S : Finset V) :
    BKLOT.dg X v S ≤ ∑ j : Fin nc, BKLOT.dg X v (Vortex.cls part S j) := by
  conv_lhs => rw [P_eq_biUnion_clsK part S]
  unfold BKLOT.dg
  have : BKLOT.nbIn X v ((univ : Finset (Fin nc)).biUnion fun j => Vortex.cls part S j) =
      (univ : Finset (Fin nc)).biUnion fun j => BKLOT.nbIn X v (Vortex.cls part S j) := by
    ext z; simp only [BKLOT.mem_nbIn, mem_biUnion]; tauto
  rw [this]
  exact card_biUnion_le

theorem codeg_P_le_sumK (part : V → Fin nc) (X : Finset (Sym2 V)) (x y : V) (S : Finset V) :
    BKLOT.codeg X x y S ≤ ∑ j : Fin nc, BKLOT.codeg X x y (Vortex.cls part S j) := by
  unfold BKLOT.codeg
  have : BKLOT.nbIn X x S ∩ BKLOT.nbIn X y S = (univ : Finset (Fin nc)).biUnion
      fun j => BKLOT.nbIn X x (Vortex.cls part S j) ∩ BKLOT.nbIn X y (Vortex.cls part S j) := by
    ext z
    simp only [mem_inter, BKLOT.mem_nbIn, mem_biUnion, mem_univ, true_and, Vortex.cls,
      mem_filter]
    constructor
    · rintro ⟨⟨hz, h1⟩, -, h2⟩; exact ⟨part z, ⟨⟨hz, rfl⟩, h1⟩, ⟨hz, rfl⟩, h2⟩
    · rintro ⟨j, ⟨⟨hz, -⟩, h1⟩, -, h2⟩; exact ⟨⟨hz, h1⟩, hz, h2⟩
  rw [this]
  exact card_biUnion_le

/-- The degree of a vertex is the sum of its degrees into the classes. -/
theorem edeg_le_sum_dg (part : V → Fin nc) (X : Finset (Sym2 V)) (v : V) :
    BKLOT.edeg X v ≤ ∑ j : Fin nc, BKLOT.dg X v (Vortex.cls part univ j) :=
  (edeg_le_card_nbr X v).trans (card_nbr_eq_sum_dcl part X v).le

/-- `K_r`-decompositions lift from a subtype. -/
theorem HasKDecomp.liftK {S : Finset V} {r : ℕ} {F : Finset (Sym2 S)} (h : HasKDecomp r F) :
    HasKDecomp r (BKLOT.lift S F) := by
  obtain ⟨D, hD⟩ := h
  exact ⟨_, hD.image Subtype.val_injective.injOn⟩

/-- A `K_r`-decomposition of the edge set of `G` is a clique decomposition of `G`. -/
theorem isCliqueDecomp_of_hasKDecomp {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : HasKDecomp r G.edgeFinset) : ∃ D, IsCliqueDecomp r G D := by
  obtain ⟨D, hD3, hDd, hDu⟩ := h
  have hsub : ∀ t ∈ D, kE t ⊆ G.edgeFinset := fun t ht => hDu ▸ subset_biUnion_of_mem _ ht
  refine ⟨D, fun t ht => ?_, fun s hs t ht hst => ?_, fun e he => ?_⟩
  · rw [SimpleGraph.mem_cliqueFinset_iff]
    refine ⟨fun x hx y hy hxy => ?_, hD3 t ht⟩
    have := hsub t ht (mem_kE_of hx hy hxy)
    rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this
  · by_contra hc
    push Not at hc
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hc
    exact disjoint_left.1 (hDd s hs t ht hst)
      (mem_kE_of (mem_inter.1 hx).1 (mem_inter.1 hy).1 hxy)
      (mem_kE_of (mem_inter.1 hx).2 (mem_inter.1 hy).2 hxy)
  · rw [← hDu] at he
    obtain ⟨t, ht, het⟩ := mem_biUnion.1 he
    exact ⟨t, ht, mem_filter.2 ⟨hDu ▸ mem_biUnion.2 ⟨t, ht, het⟩,
      fun v hv => mem_of_mem_kE het hv⟩⟩

section Assemble

variable {P : ℕ → Finset V} {k : ℕ} {E G0 R B B' G4 : Finset (Sym2 V)}

open BKLOT in
/-- **The final decomposition of Lemma 11.1 for `K_r`.** -/
theorem assemble111K {r : ℕ} (hRX : R ⊆ crossK P k E) (hG0 : G0 ⊆ E \ crossK P k E)
    (hBR : Disjoint B R) (hBE : B ⊆ E) (hBG0 : Disjoint B G0) (hB' : B' ⊆ B)
    (hG4 : G4 ⊆ g3 P k E R B) (hcov : ∀ v, ∃ i < k, v ∈ P i)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hF1 : HasKDecomp r (g3 P k E R B \ G4)) (hF2 : HasKDecomp r (B \ B'))
    {M : ℕ → Finset (Sym2 V)}
    (hM : ∀ i < k, M i ⊆ g6 P k E G0 R B B' G4 ∧ ∀ e ∈ M i, ∀ v ∈ e, v ∈ P i)
    (hF3 : HasKDecomp r ((range k).biUnion fun i => toPart (g6 P k E G0 R B B' G4) P i ∪ M i)) :
    ((B \ B') \ crossK P k E ∪ (range k).biUnion M) ⊆ (E \ G0) \ crossK P k E ∧
      HasKDecomp r (crossK P k E ∪ ((B \ B') \ crossK P k E ∪ (range k).biUnion M)) := by
  set X := crossK P k E with hX
  set G6 := g6 P k E G0 R B B' G4 with hG6
  have hMX : ∀ i < k, ∀ e ∈ M i, e ∉ X := by
    intro i hi e he hx
    refine (mem_filter.1 hx).2 i hi fun v hv => (hM i hi).2 e he v hv
  have hMG6 : ∀ i < k, M i ⊆ G6 := fun i hi => (hM i hi).1
  have hG6E : G6 ⊆ E \ G0 := g6_subset_sdiff hB' hBE
  refine ⟨union_subset (fun e he => ?_) (biUnion_subset.2 fun i hi e he => ?_), ?_⟩
  · obtain ⟨he1, he2⟩ := mem_sdiff.1 he
    have heB := (mem_sdiff.1 he1).1
    exact mem_sdiff.2 ⟨mem_sdiff.2 ⟨hBE heB, fun h => disjoint_left.1 hBG0 heB h⟩, he2⟩
  · have hi := mem_range.1 hi
    exact mem_sdiff.2 ⟨hG6E (hMG6 i hi he), hMX i hi e he⟩
  have hF3' : (range k).biUnion (fun i => toPart G6 P i ∪ M i) =
      crossK P k G6 ∪ (range k).biUnion M := by
    rw [biUnion_union, biUnion_toPart hdisjP hcov]
  rw [hF3'] at hF3
  have hset : X ∪ ((B \ B') \ X ∪ (range k).biUnion M) =
      (g3 P k E R B \ G4 ∪ (B \ B')) ∪ (crossK P k G6 ∪ (range k).biUnion M) := by
    ext e
    simp only [mem_union]
    constructor
    · rintro (hx | (hb | hm))
      · by_cases h3 : e ∈ g3 P k E R B
        · by_cases h4 : e ∈ G4
          · refine Or.inr (Or.inl (mem_filter.2 ⟨(mem_g6_cross hRX hG0 hBR hBE hB' hG4
              (Or.inl hx)).2 (Or.inr (Or.inl h4)), (mem_filter.1 hx).2⟩))
          · exact Or.inl (Or.inl (mem_sdiff.2 ⟨h3, h4⟩))
        · by_cases hb : e ∈ B
          · by_cases hb' : e ∈ B'
            · exact Or.inr (Or.inl (mem_filter.2 ⟨(mem_g6_cross hRX hG0 hBR hBE hB' hG4
                (Or.inl hx)).2 (Or.inr (Or.inr hb')), (mem_filter.1 hx).2⟩))
            · exact Or.inl (Or.inr (mem_sdiff.2 ⟨hb, hb'⟩))
          · have hR : e ∈ R := by
              by_contra hR
              exact h3 (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hx, hR⟩, hb⟩)
            exact Or.inr (Or.inl (mem_filter.2 ⟨(mem_g6_cross hRX hG0 hBR hBE hB' hG4
              (Or.inl hx)).2 (Or.inl hR), (mem_filter.1 hx).2⟩))
      · exact Or.inl (Or.inr (mem_sdiff.1 hb).1)
      · exact Or.inr (Or.inr hm)
    · rintro ((h3 | hb) | (hc | hm))
      · exact Or.inl ((mem_sdiff.1 (mem_sdiff.1 (mem_sdiff.1 h3).1).1).1)
      · by_cases hx : e ∈ X
        · exact Or.inl hx
        · exact Or.inr (Or.inl (mem_sdiff.2 ⟨hb, hx⟩))
      · have hc' := mem_filter.1 hc
        exact Or.inl (mem_filter.2 ⟨g6_subset hB' hBE hc'.1, hc'.2⟩)
      · exact Or.inr (Or.inr hm)
  rw [hset]
  have hG3B : Disjoint (g3 P k E R B) B := disjoint_left.2 fun e h1 h2 => (mem_sdiff.1 h1).2 h2
  have hd12 : Disjoint (g3 P k E R B \ G4) (B \ B') :=
    disjoint_left.2 fun e h1 h2 => disjoint_left.1 hG3B (mem_sdiff.1 h1).1 (mem_sdiff.1 h2).1
  have hF3G6 : crossK P k G6 ∪ (range k).biUnion M ⊆ G6 :=
    union_subset (crossK_subset _ _ _) (biUnion_subset.2 fun i hi => hMG6 i (mem_range.1 hi))
  have hd3 : Disjoint (g3 P k E R B \ G4 ∪ (B \ B')) G6 := by
    refine disjoint_left.2 fun e h1 h2 => ?_
    obtain ⟨h2a, -⟩ := mem_sdiff.1 h2
    rcases mem_union.1 h1 with h1 | h1
    · rcases mem_union.1 h2a with h2a | h2a
      · exact (mem_sdiff.1 (mem_sdiff.1 h2a).1).2 h1
      · exact disjoint_left.1 hG3B (mem_sdiff.1 h1).1 (hB' h2a)
    · rcases mem_union.1 h2a with h2a | h2a
      · exact (mem_sdiff.1 h2a).2 (mem_sdiff.1 h1).1
      · exact (mem_sdiff.1 h1).2 h2a
  exact (hF1.union hF2 hd12).union hF3 (disjoint_of_subset_right hF3G6 hd3)

end Assemble


end BKLOTGen
