/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.DegExistsKr

/-!
# A balancing graph for `K_r` (Lemma 10.1 of BKLOT)

First find an edge balancing graph `B_e ⊆ G` (Proposition 10.7, `exists_edge_balancingK`), then a
degree balancing graph `B_d` in `G - B_e` (Propositions 10.10 and 10.11,
`exists_degree_balancingK`). Their union `B` has a `K_r`-decomposition, is locally balanced and has
bounded maximum degree. For a `K_r`-divisible graph `H` edge-disjoint from `B` whose degrees into
the cells of every part of the classes other than its own differ by at most `D` (P2), the edge
balancing graph gives `B'_e ⊆ B_e` such that `H₁ = H ∪ B'_e` satisfies (Q2), and (Q3) with
`D + Δ(B_e)`; then the degree balancing graph gives `B'_d ⊆ B_d`, and `H ∪ B'_e ∪ B'_d` has, at every
vertex of a part `a`, the same degree into all the cells of a later part `b` of the classes other
than its own, while `B - (B'_e ∪ B'_d)` has a `K_r`-decomposition.

The room conditions are explicit; the asymptotic form is left to Lemma 11.1.
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen.Bal

variable {W : Type*} [Fintype W] [DecidableEq W] {s : ℕ}

open ThK

theorem dg_le_edegK (X : Finset (Sym2 W)) (x : W) (T : Finset W) : dg X x T ≤ edeg X x :=
  (card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, (mem_nbIn.1 hy).2⟩).trans
    (card_nbrs_le_edeg X x)

/-- **Lemma 10.1 for `K_r`**: a balancing graph. -/
theorem exists_balancingK (hs : 1 ≤ s) (G : SimpleGraph W) [DecidableRel G.Adj]
    (part : W → Fin (s + 2)) (P : ℕ → Finset W)
    {k n N ℓ θ₁ θ₂ θ₃ θ₄ θr q σ c₀ cm D : ℕ} (w₀ : W)
    (hG3 : ∀ x y, G.Adj x y → part x ≠ part y)
    (hpart : ∀ i, #(univ.filter fun w => part w = i) = n)
    (hcover : ∀ j : Fin (s + 2), Vortex.cls part univ j =
      (range k).biUnion fun i => Vortex.cls part (P i) j)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hN : ∀ I : MGK k s, I.Irreducible → I ≤ NcstK k s N)
    (hσ : ∀ x (v : KV k s), part x ≠ v.2 →
      #((cellK part P v).filter fun w => ¬ G.Adj x w) ≤ σ)
    (hc₀ : ∀ v : KV k s, c₀ ≤ #(cellK part P v)) (hcm : ∀ v : KV k s, #(cellK part P v) ≤ cm)
    (hq : 0 < q) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hθ₃ : 0 < θ₃) (hθ₄ : 0 < θ₄) (hθr : 0 < θr)
    (hroom₁ : (s + 1) * Δ₁K k s N θ₁ + 2 * ℓ * B₁K k s N ^ 2 / θ₁ + B₁K k s N <
      c₀ - (s + 1) * (σ + 1))
    (hroom₂ : 2 * (s + 1) * (θ₂ + AbK k s N + nOptK k s * Δ₁K k s N θ₁ * AbK k s N) +
      2 * (ℓ * nOptK k s) * AbK k s N ^ 2 / θ₂ + AbK k s N <
      n - 2 * (s + 1) * (k * σ + cm + Δ₁K k s N θ₁) - 2 * (s + 1) - B₁K k s N)
    (hroom₃ : (s + 1) * Δ₃K k s cm q θ₃ +
        2 * ((s + 2) * n * rookDegK k s cm q) * BDK s ^ 2 / θ₃ + BDK s <
      c₀ - (s + 1) * (σ + ΔeK k s N θ₁ θ₂ + 1))
    (hroom₄ : 2 * (s + 1) * (θ₄ + ADK s + 2 * Δ₃K k s cm q θ₃ * ADK s) +
      2 * ((s + 2) * n * rookDegK k s cm q * 2) * ADK s ^ 2 / θ₄ + ADK s <
      n - 2 * (s + 1) * (k * (σ + ΔeK k s N θ₁ θ₂) + cm + Δ₃K k s cm q θ₃) - 2 * (s + 1) -
        BDK s)
    (hroomr : 2 * (θr + 3 + (D + ΔeK k s N θ₁ θ₂) * 3) +
        2 * (cm * (D + ΔeK k s N θ₁ θ₂)) * 3 ^ 2 / θr + 3 < c₀ / q ^ 2 - 2)
    (hℓ : (s + 2) ^ 2 * k ^ 2 * (3 * (D * cm)) ≤ ℓ) :
    ∃ B : Finset (Sym2 W), B ⊆ G.edgeFinset ∧ HasKDecomp (s + 2) B ∧
      (∀ x, edeg B x ≤ ΔeK k s N θ₁ θ₂ + ΔdK k s cm q θ₃ θ₄) ∧
      (∀ i < k, ∀ x ∈ P i, ∀ j j', j ≠ part x → j' ≠ part x →
        dg B x (Vortex.cls part (P i) j) = dg B x (Vortex.cls part (P i) j')) ∧
      ∀ H : Finset (Sym2 W), Disjoint H B →
        (∀ v, ∀ j j', j ≠ part v → j' ≠ part v →
          dg H v (Vortex.cls part univ j) = dg H v (Vortex.cls part univ j')) →
        (∀ (i : Fin k) (v : W) (j j' : Fin (s + 2)), j ≠ part v → j' ≠ part v →
          dg H v (Vortex.cls part (P i) j) ≤ dg H v (Vortex.cls part (P i) j') + D) →
        ∃ B' ⊆ B, HasKDecomp (s + 2) (B \ B') ∧
          ∀ a < k, ∀ b < k, a < b → ∀ v ∈ P a, ∀ c c' : Fin (s + 2), c ≠ part v →
            c' ≠ part v →
            dg (H ∪ B') v (Vortex.cls part (P b) c) = dg (H ∪ B') v (Vortex.cls part (P b) c') := by
  classical
  obtain ⟨Be, hBeG, hBedec, hBedeg, hBeloc, hBebal⟩ := exists_edge_balancingK hs G part P w₀ hG3
    hpart hcover hdisjP hN hσ hc₀ hcm hθ₁ hθ₂ hroom₁ hroom₂
  set G₂ := delEdges G Be with hG₂
  have hσ₂ : ∀ x (a : ℕ), a < k → ∀ j : Fin (s + 2), part x ≠ j →
      #((Vortex.cls part (P a) j).filter fun w => ¬ G₂.Adj x w) ≤ σ + ΔeK k s N θ₁ θ₂ := by
    intro x a ha j hx
    have hsub : (Vortex.cls part (P a) j).filter (fun w => ¬ G₂.Adj x w) ⊆
        ((Vortex.cls part (P a) j).filter fun w => ¬ G.Adj x w) ∪
          univ.filter fun w => s(x, w) ∈ Be := by
      intro w hw
      obtain ⟨hwc, hw⟩ := mem_filter.1 hw
      by_cases hG : G.Adj x w
      · have : s(x, w) ∈ Be := by
          by_contra hn
          exact hw ⟨hG, hn⟩
        exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, this⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨hwc, hG⟩)
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
    · exact hσ x (⟨a, ha⟩, j) hx
    · exact (card_nbrs_le_edeg Be x).trans (hBedeg x)
  obtain ⟨Bd, hBdG, hBddec, hBddeg, hBdloc, hBdbal⟩ := exists_degree_balancingK hs G₂ part P
    (k := k) (n := n) (q := q) (θ₁ := θ₃) (θ₂ := θ₄) (θr := θr) (σ := σ + ΔeK k s N θ₁ θ₂)
    (c₀ := c₀) (cm := cm) (D := D + ΔeK k s N θ₁ θ₂) w₀
    (fun x y h => hG3 x y h.1) hpart hcover hdisjP hσ₂ (fun a ha j => hc₀ (⟨a, ha⟩, j))
    (fun a ha j => hcm (⟨a, ha⟩, j)) hq hθ₃ hθ₄ hθr hroom₃ hroom₄ hroomr
  have hBdBe : Disjoint Be Bd := by
    refine disjoint_left.2 fun e he he' => ?_
    exact (mem_edgeFinset_delEdges (hBdG he')).2 he
  have hBdG' : Bd ⊆ G.edgeFinset := fun e he => (mem_edgeFinset_delEdges (hBdG he)).1
  refine ⟨Be ∪ Bd, union_subset hBeG hBdG', hBedec.union hBddec hBdBe, fun x => ?_, ?_, ?_⟩
  · exact (edeg_union_le _ _ x).trans (Nat.add_le_add (hBedeg x) (hBddeg x))
  · intro i hi x hx j j' hj hj'
    rw [dg_union hBdBe, dg_union hBdBe, hBeloc i hi x hx j j' hj hj',
      hBdloc i hi x hx j j' hj hj']
  · intro H hHB hdivH hP2
    have hHBe : Disjoint H Be := hHB.mono_right subset_union_left
    have hHBd : Disjoint H Bd := hHB.mono_right subset_union_right
    obtain ⟨Be', hBe'sub, hBe'dec, g, hg⟩ := hBebal H D hHBe hdivH hP2 hℓ
    set H₁ := H ∪ Be' with hH₁
    have hH₁Bd : Disjoint H₁ Bd :=
      disjoint_union_left.2 ⟨hHBd, hBdBe.mono_left hBe'sub⟩
    have hQ2 : ∀ a < k, ∀ b < k, a < b → ∀ j c c' : Fin (s + 2), c ≠ j → c' ≠ j →
        eAB H₁ (Vortex.cls part (P a) j) (Vortex.cls part (P b) c) =
          eAB H₁ (Vortex.cls part (P a) j) (Vortex.cls part (P b) c') := by
      intro a ha b hb hab j c c' hc hc'
      have h1 := hg (⟨a, ha⟩, j) (⟨b, hb⟩, c) (Ne.symm hc)
      have h2 := hg (⟨a, ha⟩, j) (⟨b, hb⟩, c') (Ne.symm hc')
      exact h1.trans h2.symm
    have hdisjHBe' : Disjoint H Be' := hHBe.mono_right hBe'sub
    have hQ3 : ∀ a < k, ∀ b < k, a < b → ∀ v ∈ P a, ∀ c c' : Fin (s + 2), c ≠ part v →
        c' ≠ part v → dg H₁ v (Vortex.cls part (P b) c) ≤
          dg H₁ v (Vortex.cls part (P b) c') + (D + ΔeK k s N θ₁ θ₂) := by
      intro a ha b hb hab v hv c c' hc hc'
      rw [dg_union hdisjHBe', dg_union hdisjHBe']
      have h1 := hP2 ⟨b, hb⟩ v c c' hc hc'
      have h2 := (dg_le_edegK Be' v (Vortex.cls part (P b) c)).trans
        ((edeg_mono hBe'sub v).trans (hBedeg v))
      have h3 : dg H v (Vortex.cls part (P b) c) ≤ dg H v (Vortex.cls part (P b) c') + D := h1
      omega
    obtain ⟨Bd', hBd'sub, hBd'dec, hbal⟩ := hBdbal H₁ hH₁Bd hQ2 hQ3
    refine ⟨Be' ∪ Bd', union_subset_union hBe'sub hBd'sub, ?_, ?_⟩
    · have hset : (Be ∪ Bd) \ (Be' ∪ Bd') = (Be \ Be') ∪ (Bd \ Bd') := by
        ext e
        simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨h | h, hn⟩
          · exact Or.inl ⟨h, fun h' => hn (Or.inl h')⟩
          · exact Or.inr ⟨h, fun h' => hn (Or.inr h')⟩
        · rintro (⟨h, hn⟩ | ⟨h, hn⟩)
          · refine ⟨Or.inl h, ?_⟩
            rintro (h' | h')
            · exact hn h'
            · exact disjoint_left.1 hBdBe h (hBd'sub h')
          · refine ⟨Or.inr h, ?_⟩
            rintro (h' | h')
            · exact disjoint_left.1 hBdBe (hBe'sub h') h
            · exact hn h'
      rw [hset]
      exact hBe'dec.union hBd'dec (hBdBe.mono sdiff_subset sdiff_subset)
    · intro a ha b hb hab v hv c c' hc hc'
      have := hbal a ha b hb hab v hv c c' hc hc'
      rwa [hH₁, union_assoc] at this

end BKLOTGen.Bal
