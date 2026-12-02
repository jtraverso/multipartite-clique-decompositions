/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.Defs

/-!
# Counting edges against a set of edges meeting every clique

If every `r`-clique of `G` contains an edge of a set `Hs` of edges of `G`, then a fractional
`K_r`-decomposition forces `e(G) ≤ C(r, 2) |Hs|`, and every `K_r`-packing leaves at least
`e(G) - C(r, 2) |Hs|` edges uncovered. This is the counting in the proof of Proposition 3.1.
-/

@[expose] public section

open SimpleGraph Finset

namespace BKLOTGen

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma mem_edgesIn {G : SimpleGraph V} [DecidableRel G.Adj] {t : Finset V} {e : Sym2 V} :
    e ∈ edgesIn G t ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ t := by
  simp [edgesIn]

lemma edgesIn_subset_offDiag (G : SimpleGraph V) [DecidableRel G.Adj] (t : Finset V) :
    edgesIn G t ⊆ t.offDiag.image Sym2.mk.uncurry := by
  intro e he
  rw [mem_edgesIn] at he
  obtain ⟨he, hv⟩ := he
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    refine mem_image.2 ⟨(x, y), ?_, rfl⟩
    simp only [mem_offDiag]
    exact ⟨hv x (Sym2.mem_mk_left x y), hv y (Sym2.mem_mk_right x y), he.ne⟩

lemma card_edgesIn_le (G : SimpleGraph V) [DecidableRel G.Adj] (t : Finset V) :
    #(edgesIn G t) ≤ (#t).choose 2 :=
  (card_le_card (edgesIn_subset_offDiag G t)).trans (Sym2.card_image_offDiag t).le

lemma card_edgesIn_clique_le {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] {t : Finset V}
    (ht : t ∈ G.cliqueFinset r) : #(edgesIn G t) ≤ r.choose 2 := by
  have := card_edgesIn_le G t
  rwa [(mem_cliqueFinset_iff.1 ht).card_eq] at this

/-- Two vertex sets sharing an edge of `G` share two vertices. -/
lemma two_le_card_inter {G : SimpleGraph V} [DecidableRel G.Adj] {s t : Finset V} {e : Sym2 V}
    (hs : e ∈ edgesIn G s) (ht : e ∈ edgesIn G t) : 2 ≤ #(s ∩ t) := by
  rw [mem_edgesIn] at hs ht
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := (mem_edgeSet G |>.1 (mem_edgeFinset.1 hs.1)).ne
    have hsub : ({x, y} : Finset V) ⊆ s ∩ t := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact mem_inter.2 ⟨hs.2 _ (Sym2.mem_mk_left _ _), ht.2 _ (Sym2.mem_mk_left _ _)⟩
      · exact mem_inter.2 ⟨hs.2 _ (Sym2.mem_mk_right _ _), ht.2 _ (Sym2.mem_mk_right _ _)⟩
    have := card_le_card hsub
    rwa [card_pair hxy] at this

/-- A `K_r`-decomposition is a fractional `K_r`-decomposition (with `0/1` weights). -/
lemma isFracCliqueDecomp_of_isCliqueDecomp {r : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : Finset (Finset V)} (hD : IsCliqueDecomp r G D) :
    IsFracCliqueDecomp r G (fun t => if t ∈ D then 1 else 0) := by
  obtain ⟨hDc, hDp, hDe⟩ := hD
  refine ⟨fun t => by dsimp only; split_ifs <;> norm_num, fun e he => ?_⟩
  rw [← sum_filter]
  obtain ⟨t, htD, het⟩ := hDe e he
  have : ((G.cliqueFinset r).filter fun t' => e ∈ edgesIn G t').filter (· ∈ D) = {t} := by
    ext t'
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨⟨-, he'⟩, ht'⟩
      by_contra hne
      have := two_le_card_inter he' het
      have := hDp t' ht' t htD hne
      omega
    · rintro rfl
      exact ⟨⟨hDc htD, het⟩, htD⟩
  rw [this, sum_singleton]

/-- **Fractional counting.** If every `r`-clique of `G` contains an edge of `Hs ⊆ E(G)`, a
fractional `K_r`-decomposition forces `e(G) ≤ C(r, 2) |Hs|`. -/
lemma card_edge_le_of_frac {r : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {w : Finset V → ℝ}
    (hw : IsFracCliqueDecomp r G w) {Hs : Finset (Sym2 V)} (hHs : Hs ⊆ G.edgeFinset)
    (hcl : ∀ t ∈ G.cliqueFinset r, ∃ e ∈ Hs, e ∈ edgesIn G t) :
    (#G.edgeFinset : ℝ) ≤ r.choose 2 * #Hs := by
  obtain ⟨hw0, hw1⟩ := hw
  -- total weight
  set S := ∑ t ∈ G.cliqueFinset r, w t with hS
  have hswap : ∀ F : Finset (Sym2 V), F ⊆ G.edgeFinset →
      ∑ e ∈ F, ∑ t ∈ G.cliqueFinset r with e ∈ edgesIn G t, w t =
        ∑ t ∈ G.cliqueFinset r, ∑ e ∈ F with e ∈ edgesIn G t, w t := by
    intro F _
    exact sum_comm' (fun e t => by simp only [mem_filter]; tauto)
  have hG : (#G.edgeFinset : ℝ) = ∑ t ∈ G.cliqueFinset r, w t * #(edgesIn G t) := by
    have h1 : (#G.edgeFinset : ℝ) =
        ∑ e ∈ G.edgeFinset, ∑ t ∈ G.cliqueFinset r with e ∈ edgesIn G t, w t := by
      rw [sum_congr rfl hw1]; simp
    rw [h1, hswap _ subset_rfl]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
    rw [filter_mem_eq_inter,
      inter_eq_right.2 (show edgesIn G t ⊆ G.edgeFinset from filter_subset _ _)]
  have hH : (#Hs : ℝ) = ∑ t ∈ G.cliqueFinset r, w t * #(Hs.filter (· ∈ edgesIn G t)) := by
    have h1 : (#Hs : ℝ) = ∑ e ∈ Hs, ∑ t ∈ G.cliqueFinset r with e ∈ edgesIn G t, w t := by
      rw [sum_congr rfl fun e he => hw1 e (hHs he)]; simp
    rw [h1, hswap _ hHs]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
  have hGle : (#G.edgeFinset : ℝ) ≤ r.choose 2 * S := by
    rw [hG, hS, mul_sum]
    refine sum_le_sum fun t ht => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_edgesIn_clique_le G ht) (hw0 t)
  have hHge : S ≤ #Hs := by
    rw [hH, hS]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨e, heH, het⟩ := hcl t ht
    have : (1 : ℝ) ≤ #(Hs.filter (· ∈ edgesIn G t)) := by
      exact_mod_cast card_pos.2 ⟨e, mem_filter.2 ⟨heH, het⟩⟩
    nlinarith [hw0 t]
  calc (#G.edgeFinset : ℝ) ≤ r.choose 2 * S := hGle
    _ ≤ r.choose 2 * #Hs := mul_le_mul_of_nonneg_left hHge (by positivity)

/-- The edges of `G` covered by no member of `D`. -/
def uncovered (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset (Finset V)) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∀ t ∈ D, e ∉ edgesIn G t

/-- **Packing counting.** If every `r`-clique of `G` contains an edge of `Hs ⊆ E(G)`, every
collection of `r`-cliques pairwise sharing at most one vertex leaves at least
`e(G) - C(r, 2) |Hs|` edges uncovered. -/
lemma card_uncovered_ge {r : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : Finset (Finset V)} (hDc : D ⊆ G.cliqueFinset r)
    (hDp : ∀ s ∈ D, ∀ t ∈ D, s ≠ t → #(s ∩ t) ≤ 1) {Hs : Finset (Sym2 V)}
    (hcl : ∀ t ∈ G.cliqueFinset r, ∃ e ∈ Hs, e ∈ edgesIn G t) :
    (#G.edgeFinset : ℝ) - r.choose 2 * #Hs ≤ #(uncovered G D) := by
  unfold uncovered
  classical
  -- `D` injects into `Hs`
  have hDH : #D ≤ #Hs := by
    refine card_le_card_of_forall_subsingleton (fun t e => e ∈ edgesIn G t)
      (fun t ht => hcl t (hDc ht)) fun e _ s hs t ht => ?_
    simp only [coe_filter, Set.mem_ofPred_eq] at hs ht
    by_contra hne
    have h2 := two_le_card_inter hs.2 ht.2
    have := hDp s hs.1 t ht.1 hne
    omega
  -- covered edges
  have hcov : #(G.edgeFinset.filter fun e => ¬ ∀ t ∈ D, e ∉ edgesIn G t) ≤ r.choose 2 * #D := by
    have hsub : (G.edgeFinset.filter fun e => ¬ ∀ t ∈ D, e ∉ edgesIn G t) ⊆
        D.biUnion (edgesIn G) := by
      intro e he
      simp only [mem_filter, not_forall, not_not] at he
      obtain ⟨-, t, ht, het⟩ := he
      exact mem_biUnion.2 ⟨t, ht, het⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ t ∈ D, #(edgesIn G t) ≤ ∑ _t ∈ D, r.choose 2 :=
          sum_le_sum fun t ht => card_edgesIn_clique_le G (hDc ht)
      _ = r.choose 2 * #D := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsplit := card_filter_add_card_filter_not (s := G.edgeFinset)
    (fun e => ∀ t ∈ D, e ∉ edgesIn G t)
  have h1 : (#G.edgeFinset : ℝ) ≤ #(G.edgeFinset.filter fun e => ∀ t ∈ D, e ∉ edgesIn G t) +
      r.choose 2 * #D := by
    have : #G.edgeFinset ≤ #(G.edgeFinset.filter fun e => ∀ t ∈ D, e ∉ edgesIn G t) +
        r.choose 2 * #D := by omega
    exact_mod_cast this
  have h2 : (r.choose 2 : ℝ) * #D ≤ r.choose 2 * #Hs :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hDH) (by positivity)
  linarith

end BKLOTGen
