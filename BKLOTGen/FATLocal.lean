/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.FATDev
public import BKLOTGen.Counting
public import BKLOTGen.Lemma81KrCore

/-!
# Fractional ⇒ approximate: the fractional decomposition of one sample

`local_frac`: on a sample `σ` (an `m`-subset `σ i` of every class) in which every sampled vertex
has at least `D` neighbours in every other sampled class and the class degrees differ by at most
`a`, the divisibility correction `Vortex.exists_divisible_removal` and the fractional threshold
(applied to the sampled graph, a graph on the subtype of sampled vertices) give weights `w` on
the `r`-cliques of `G` inside `σ` and a set `L` of edges inside `σ` such that every edge `e` of
`G` has load `[e ∈ L]`, and `L` misses at most `r² m (c + 2a + 1)` edges of `G[σ]`.
-/

@[expose] public section

open Finset SimpleGraph

namespace BKLOTGen.FA

set_option linter.unusedSectionVars false

/-- Summing over the fibres of `g` above a subset `S`. -/
theorem sum_fiber {α β : Type*} [DecidableEq β] (S : Finset β) (T : Finset α) (g : α → β)
    (f : α → ℝ) :
    ∑ K ∈ S, ∑ K' ∈ T with g K' = K, f K' = ∑ K' ∈ T with g K' ∈ S, f K' := by
  rw [← sum_fiberwise_of_maps_to (s := T.filter (g · ∈ S)) (t := S)
    (fun i hi => (mem_filter.1 hi).2)]
  refine sum_congr rfl fun K hK => ?_
  rw [filter_filter]
  congr 1
  refine filter_congr fun K' _ => ?_
  constructor
  · intro h; exact ⟨h ▸ hK, h⟩
  · exact fun h => h.2

/-- Edges of an edge set are covered by the vertex-class degrees. -/
theorem card_le_sum_dcl {U : Type*} [Fintype U] [DecidableEq U] {nc : ℕ} (part : U → Fin nc)
    (H : Finset (Sym2 U)) : #H ≤ ∑ a, ∑ j, Vortex.dcl part H a j := by
  have hsub : H ⊆ univ.biUnion fun a => univ.biUnion fun j =>
      ((Vortex.cl part j).filter fun b => s(a, b) ∈ H).image fun b => s(a, b) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      refine mem_biUnion.2 ⟨a, mem_univ _, mem_biUnion.2 ⟨part b, mem_univ _, ?_⟩⟩
      exact mem_image.2 ⟨b, mem_filter.2 ⟨by simp [Vortex.cl], he⟩, rfl⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun a _ => ?_))
  exact card_biUnion_le.trans (sum_le_sum fun j _ => card_image_le)

variable {W : Type} [Fintype W] [DecidableEq W] {r : ℕ}

/-- **The fractional decomposition of one sample.** -/
theorem local_frac (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin r)
    (hG : ∀ u v, G.Adj u v → part u ≠ part v) {m : ℕ} {σ : Fin r → Finset W}
    (hσ : ∀ i, σ i ⊆ Vortex.cl part i ∧ #(σ i) = m) (hm : 0 < m) {D a c : ℕ} {δ' : ℝ}
    (hD : ∀ v, v ∈ σ (part v) → ∀ j, j ≠ part v →
      D ≤ #((σ j).filter fun y => s(v, y) ∈ G.edgeFinset))
    (hbal : ∀ v, v ∈ σ (part v) → ∀ j j', j ≠ part v → j' ≠ part v →
      #((σ j).filter fun y => s(v, y) ∈ G.edgeFinset) ≤
        #((σ j').filter fun y => s(v, y) ∈ G.edgeFinset) + a)
    (hroom : (m - D) * (c + a + (a + 1)) + 2 * (c + a + (a + 1)) ^ 2 + 2 * (c + a + (a + 1)) <
      D * c)
    (hden : δ' * m + ((c + a + (a + 1) : ℕ) : ℝ) ≤ D)
    (hfrac : ∀ (U : Type) [Fintype U] [DecidableEq U] (G' : SimpleGraph U) [DecidableRel G'.Adj]
      (part' : U → Fin r), IsDenseDivisible G' part' m δ' → ∃ w, IsFracCliqueDecomp r G' w) :
    ∃ w : Finset W → ℝ, ∃ L : Finset (Sym2 W),
      (∀ K, 0 ≤ w K) ∧
      (∀ K, w K ≠ 0 → K ∈ G.cliqueFinset r ∧ ∀ x ∈ K, x ∈ σ (part x)) ∧
      L ⊆ G.edgeFinset ∧ (∀ e ∈ L, ∀ x ∈ e, x ∈ σ (part x)) ∧
      (∀ e ∈ G.edgeFinset,
        ∑ K ∈ G.cliqueFinset r with e ∈ edgesIn G K, w K = if e ∈ L then 1 else 0) ∧
      #(G.edgeFinset.filter (InSE part σ)) ≤
        #L + r * m * r * (c + a + (a + 1)) := by
  classical
  -- the sampled vertices
  let U := {x : W // x ∈ σ (part x)}
  let part' : U → Fin r := fun x => part x.1
  let emb : U ↪ W := Function.Embedding.subtype _
  have hpart : ∀ {i : Fin r} {y : W}, y ∈ σ i → part y = i := fun {i} {y} hy => by
    have := (hσ i).1 hy
    simpa [Vortex.cl] using this
  have hmapcl : ∀ (P : W → Prop) [DecidablePred P] (j : Fin r),
      ((Vortex.cl part' j).filter fun b => P b.1).map emb = (σ j).filter P := by
    intro P _ j
    ext y
    simp only [mem_map, mem_filter, Vortex.cl, mem_univ, true_and, emb,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨b, ⟨hb, hP⟩, rfl⟩
      exact ⟨hb ▸ b.2, hP⟩
    · rintro ⟨hy, hP⟩
      have hj := hpart hy
      exact ⟨⟨y, by rw [hj]; exact hy⟩, ⟨hj, hP⟩, rfl⟩
  have hcl' : ∀ j, #(Vortex.cl part' j) = m := by
    intro j
    have h := hmapcl (fun _ => True) j
    rw [filter_true_of_mem (fun _ _ => trivial), filter_true_of_mem (fun _ _ => trivial)] at h
    rw [← card_map emb, h, (hσ j).2]
  -- the sampled edges
  let E' : Finset (Sym2 U) := univ.filter fun e => Sym2.map Subtype.val e ∈ G.edgeFinset
  have hE' : ∀ a b : U, s(a, b) ∈ E' ↔ G.Adj a.1 b.1 := by
    intro a b
    simp [E', Sym2.map_mk]
  have hdcl : ∀ (v : U) (j : Fin r), Vortex.dcl part' E' v j =
      #((σ j).filter fun y => s(v.1, y) ∈ G.edgeFinset) := by
    intro v j
    unfold Vortex.dcl
    rw [← hmapcl (fun y => s(v.1, y) ∈ G.edgeFinset) j, card_map]
    congr 1
    refine filter_congr fun b _ => ?_
    rw [hE', mem_edgeFinset, mem_edgeSet]
  have hG3 : ∀ x y, s(x, y) ∈ E' → part' x ≠ part' y := fun x y h => hG _ _ ((hE' x y).1 h)
  obtain ⟨H, hHE, hdivH, hHdeg⟩ := Vortex.exists_divisible_removal part' E' hcl' hm hG3
    (D := D) (a := a) (c := c)
    (fun v j hj => (hdcl v j).symm ▸ hD v.1 v.2 j hj)
    (fun v j j' hj hj' => by rw [hdcl, hdcl]; exact hbal v.1 v.2 j j' hj hj') hroom
  set X := c + a + (a + 1) with hX
  -- the sampled graph
  set E'' := E' \ H with hE''
  have hloop : ∀ e ∈ E'', ¬ e.IsDiag := by
    intro e he hd
    induction e using Sym2.ind with
    | _ u v =>
      rw [Sym2.mk_isDiag_iff] at hd
      subst hd
      exact hG3 u u (mem_sdiff.1 he).1 rfl
  set G'' := BKLOT.graphOf E'' with hG''
  have hEG : G''.edgeFinset = E'' := BKLOT.edgeFinset_graphOf hloop
  have hdeg : ∀ v (i : Fin r), #{u | G''.Adj v u ∧ part' u = i} = Vortex.dcl part' E'' v i := by
    intro v i
    unfold Vortex.dcl Vortex.cl
    congr 1
    ext u
    simp only [mem_filter, mem_univ, true_and, BKLOT.graphOf_adj, G'']
    constructor
    · rintro ⟨⟨h, -⟩, hu⟩; exact ⟨hu, h⟩
    · rintro ⟨hu, h⟩
      exact ⟨⟨h, fun hvu => hG3 v u (mem_sdiff.1 h).1 (hvu ▸ rfl)⟩, hu⟩
  have hDD : IsDenseDivisible G'' part' m δ' := by
    refine ⟨fun u v h => hG3 u v (mem_sdiff.1 (BKLOT.graphOf_adj.1 h).1).1,
      fun v i j hi hj => ?_, fun i => hcl' i, fun v i hi => ?_⟩
    · unfold degTo
      rw [hdeg, hdeg]
      exact hdivH v i j hi hj
    · have hsplit : Vortex.dcl part' E'' v i + Vortex.dcl part' H v i = Vortex.dcl part' E' v i :=
        ResKr.dclK_sdiff_add part' hHE v i
      have hle : Vortex.dcl part' H v i ≤ X := hHdeg v i
      have h1 : D ≤ Vortex.dcl part' E' v i := (hdcl v i).symm ▸ hD v.1 v.2 i hi
      have h2 : (D : ℝ) ≤ Vortex.dcl part' E'' v i + X := by
        have : D ≤ Vortex.dcl part' E'' v i + X := by omega
        exact_mod_cast this
      have h3 : (#{u | part' u = i ∧ G''.Adj v u} : ℝ) = Vortex.dcl part' E'' v i := by
        rw [← hdeg v i]
        congr 2; ext u; simp [and_comm]
      rw [h3]
      push_cast at hden
      linarith
  obtain ⟨w'', hw''0, hw''1⟩ := hfrac U G'' part' hDD
  -- cliques of `G''` are cliques of `G`
  have hadj : ∀ a b : U, G''.Adj a b → G.Adj a.1 b.1 := fun a b h =>
    (hE' a b).1 (mem_sdiff.1 (BKLOT.graphOf_adj.1 h).1).1
  have hclmap : ∀ K' ∈ G''.cliqueFinset r, K'.map emb ∈ G.cliqueFinset r := by
    intro K' hK'
    rw [mem_cliqueFinset_iff] at hK' ⊢
    refine ⟨?_, by rw [card_map]; exact hK'.card_eq⟩
    intro x hx y hy hxy
    simp only [coe_map, Set.mem_image, mem_coe, emb, Function.Embedding.coe_subtype] at hx hy
    obtain ⟨a', ha, rfl⟩ := hx
    obtain ⟨b', hb, rfl⟩ := hy
    exact hadj a' b' (hK'.isClique ha hb fun h => hxy (h ▸ rfl))
  have hinS : ∀ (K' : Finset U), ∀ x ∈ K'.map emb, x ∈ σ (part x) := by
    intro K' x hx
    obtain ⟨a', -, rfl⟩ := mem_map.1 hx
    exact a'.2
  -- the weights
  set w : Finset W → ℝ := fun K => ∑ K' ∈ G''.cliqueFinset r with K'.map emb = K, w'' K' with hw
  set L : Finset (Sym2 W) := G''.edgeFinset.image (Sym2.map Subtype.val) with hL
  have hLinj : Function.Injective (Sym2.map (Subtype.val : U → W)) :=
    Sym2.map.injective Subtype.val_injective
  refine ⟨w, L, fun K => sum_nonneg fun K' _ => hw''0 K', ?_, ?_, ?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨K', hK', rfl⟩ : ∃ K' ∈ G''.cliqueFinset r, K'.map emb = K := by
      by_contra hne
      push_neg at hne
      exact hK (sum_eq_zero fun K' hK' => absurd (mem_filter.1 hK').2 (hne K' (mem_filter.1 hK').1))
    exact ⟨hclmap K' hK', hinS K'⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := mem_image.1 he
    induction e' using Sym2.ind with
    | _ a b =>
      rw [Sym2.map_mk, mem_edgeFinset, mem_edgeSet]
      exact hadj a b (by rwa [mem_edgeFinset, mem_edgeSet] at he')
  · intro e he x hx
    obtain ⟨e', -, rfl⟩ := mem_image.1 he
    obtain ⟨a', -, rfl⟩ := Sym2.mem_map.1 hx
    exact a'.2
  · intro e he
    rw [show (∑ K ∈ G.cliqueFinset r with e ∈ edgesIn G K, w K) =
      ∑ K' ∈ G''.cliqueFinset r with K'.map emb ∈ (G.cliqueFinset r).filter
        (fun K => e ∈ edgesIn G K), w'' K' from sum_fiber _ _ _ _]
    have hfil : ∀ K' ∈ G''.cliqueFinset r, (K'.map emb ∈ (G.cliqueFinset r).filter
        (fun K => e ∈ edgesIn G K) ↔ ∀ x ∈ e, x ∈ K'.map emb) := by
      intro K' hK'
      rw [mem_filter, mem_edgesIn]
      exact ⟨fun h => h.2.2, fun h => ⟨hclmap K' hK', he, h⟩⟩
    rw [filter_congr hfil]
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := by rwa [mem_edgeFinset, mem_edgeSet] at he
      by_cases hin : x ∈ σ (part x) ∧ y ∈ σ (part y)
      · set a' : U := ⟨x, hin.1⟩
        set b' : U := ⟨y, hin.2⟩
        have hmemK : ∀ K' : Finset U, (∀ z ∈ s(x, y), z ∈ K'.map emb) ↔ a' ∈ K' ∧ b' ∈ K' := by
          intro K'
          simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, mem_map, emb,
            Function.Embedding.coe_subtype]
          constructor
          · rintro ⟨⟨a₁, ha₁, e₁⟩, ⟨b₁, hb₁, e₂⟩⟩
            have : a₁ = a' := Subtype.ext e₁
            have : b₁ = b' := Subtype.ext e₂
            subst_vars
            exact ⟨ha₁, hb₁⟩
          · rintro ⟨ha, hb⟩
            exact ⟨⟨a', ha, rfl⟩, ⟨b', hb, rfl⟩⟩
        have hab : a' ≠ b' := fun h => hxy.ne (congrArg Subtype.val h)
        have hmapab : Sym2.map Subtype.val s(a', b') = s(x, y) := by rw [Sym2.map_mk]
        by_cases hE : s(a', b') ∈ G''.edgeFinset
        · have hL' : s(x, y) ∈ L := mem_image.2 ⟨_, hE, hmapab⟩
          rw [if_pos hL', ← hw''1 _ hE]
          refine sum_congr ?_ fun _ _ => rfl
          refine filter_congr fun K' _ => ?_
          rw [hmemK, mem_edgesIn]
          simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
          exact ⟨fun h => ⟨hE, h⟩, fun h => h.2⟩
        · have hL' : s(x, y) ∉ L := by
            intro h
            obtain ⟨e', he', he'eq⟩ := mem_image.1 h
            rw [← hmapab] at he'eq
            exact hE (hLinj he'eq ▸ he')
          rw [if_neg hL']
          refine sum_eq_zero fun K' hK' => ?_
          rw [mem_filter, hmemK] at hK'
          exfalso
          obtain ⟨hK', ha, hb⟩ := hK'
          have := (mem_cliqueFinset_iff.1 hK').isClique ha hb hab
          exact hE (by rw [mem_edgeFinset, mem_edgeSet]; exact this)
      · have hL' : s(x, y) ∉ L := by
          intro h
          obtain ⟨e', -, he'eq⟩ := mem_image.1 h
          induction e' using Sym2.ind with
          | _ a b =>
            rw [Sym2.map_mk, Sym2.eq_iff] at he'eq
            rcases he'eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hin ⟨h1 ▸ a.2, h2 ▸ b.2⟩
            · exact hin ⟨h2 ▸ b.2, h1 ▸ a.2⟩
        rw [if_neg hL']
        refine sum_eq_zero fun K' hK' => ?_
        rw [mem_filter] at hK'
        exfalso
        exact hin ⟨hinS K' x (hK'.2 x (Sym2.mem_mk_left x y)),
          hinS K' y (hK'.2 y (Sym2.mem_mk_right x y))⟩
  · -- counting
    have hcardL : #L = #E'' := by
      rw [hL, card_image_of_injective _ hLinj, hEG]
    have himg : E'.image (Sym2.map Subtype.val) =
        G.edgeFinset.filter (InSE part σ) := by
      ext e
      simp only [mem_image, mem_filter, InSE]
      constructor
      · rintro ⟨e', he', rfl⟩
        refine ⟨(mem_filter.1 he').2, fun x hx => ?_⟩
        obtain ⟨a', -, rfl⟩ := Sym2.mem_map.1 hx
        exact a'.2
      · rintro ⟨he, hin⟩
        induction e using Sym2.ind with
        | _ x y =>
          refine ⟨s(⟨x, hin x (Sym2.mem_mk_left x y)⟩, ⟨y, hin y (Sym2.mem_mk_right x y)⟩),
            ?_, by rw [Sym2.map_mk]⟩
          exact mem_filter.2 ⟨mem_univ _, by rw [Sym2.map_mk]; exact he⟩
    rw [← himg, card_image_of_injective _ hLinj, hcardL]
    have hH : #H ≤ r * m * r * X := by
      refine (card_le_sum_dcl part' H).trans ?_
      have hU : Fintype.card U = r * m := card_univ_eq part' hcl'
      calc ∑ a, ∑ j, Vortex.dcl part' H a j ≤ ∑ _a : U, ∑ _j : Fin r, X :=
            sum_le_sum fun a _ => sum_le_sum fun j _ => hHdeg a j
        _ = r * m * r * X := by
            simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hU]; ring
    have : #E' ≤ #E'' + #H := card_le_card_sdiff_add_card
    omega

end BKLOTGen.FA
