/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.Counting

/-!
# The extremal graphs of Proposition 3.1

Vertices `(j, i, p)` with part `j : Fin r`, block `i : Fin (r - 1)` and position `p : Fin m`, so
every part has `n = (r - 1) m` vertices. Two vertices in different parts are adjacent if they lie
in different blocks (the graph `G₀` of the article), or if they lie in the same block and their
positions are related by a fixed `q`-regular cyclic bipartite pattern (the graph `H_q`). Every
vertex has exactly `(r - 2) m + q` neighbours in each other part, and every `r`-clique contains an
edge inside a block (pigeonhole on the `r - 1` blocks).
-/

@[expose] public section

open SimpleGraph Finset

namespace BKLOTGen

/-- Vertices of the extremal graph: part, block, position. -/
abbrev XV (r m : ℕ) : Type := Fin r × (Fin (r - 1) × Fin m)

/-- The cyclic pattern: position `p'` follows `p` by less than `q` steps modulo `m`. -/
abbrev cycLt (m q : ℕ) (p p' : Fin m) : Prop := ((p' - p : Fin m) : ℕ) < q

/-- The `q`-regular bipartite graphs inside blocks, oriented from the smaller part. -/
abbrev hAdj (r m q : ℕ) (u v : XV r m) : Prop :=
  if u.1 < v.1 then cycLt m q u.2.2 v.2.2 else cycLt m q v.2.2 u.2.2

lemma hAdj_symm {r m q : ℕ} {u v : XV r m} (huv : u.1 ≠ v.1) (h : hAdj r m q u v) :
    hAdj r m q v u := by
  unfold hAdj at *
  rcases lt_or_gt_of_ne huv with hl | hl
  · rw [if_pos hl] at h; rw [if_neg (not_lt.2 hl.le)]; exact h
  · rw [if_neg (not_lt.2 hl.le)] at h; rw [if_pos hl]; exact h

/-- The extremal graph `G_q = G₀ ∪ H_q`. -/
def xGraph (r m q : ℕ) : SimpleGraph (XV r m) where
  Adj u v := u.1 ≠ v.1 ∧ (u.2.1 ≠ v.2.1 ∨ hAdj r m q u v)
  symm := ⟨fun u v h => ⟨h.1.symm, h.2.elim (fun h' => Or.inl (Ne.symm h')) fun h' =>
    Or.inr (hAdj_symm h.1 h')⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

instance (r m q : ℕ) : DecidableRel (xGraph r m q).Adj := fun u v =>
  inferInstanceAs (Decidable (u.1 ≠ v.1 ∧ (u.2.1 ≠ v.2.1 ∨ hAdj r m q u v)))

/-- The edges inside blocks (the graph `H_q`). -/
def xH (r m q : ℕ) : SimpleGraph (XV r m) where
  Adj u v := (xGraph r m q).Adj u v ∧ u.2.1 = v.2.1
  symm := ⟨fun u v h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h => h.1.1 rfl⟩

instance (r m q : ℕ) : DecidableRel (xH r m q).Adj := fun u v =>
  inferInstanceAs (Decidable ((xGraph r m q).Adj u v ∧ u.2.1 = v.2.1))

lemma card_cycLt_right {m q : ℕ} (hq : q ≤ m) (p : Fin m) :
    #{p' : Fin m | cycLt m q p p'} = q := by
  rcases m with _ | m
  · simp at hq; subst hq; simp
  · rw [card_equiv (Equiv.subRight p) (t := {z : Fin (m + 1) | (z : ℕ) < q})
      (fun i => by simp)]
    rw [Fin.card_filter_val_lt]; omega

lemma card_cycLt_left {m q : ℕ} (hq : q ≤ m) (p : Fin m) :
    #{p' : Fin m | cycLt m q p' p} = q := by
  rcases m with _ | m
  · simp at hq; subst hq; simp
  · rw [card_equiv (Equiv.subLeft p) (t := {z : Fin (m + 1) | (z : ℕ) < q})
      (fun i => by simp)]
    rw [Fin.card_filter_val_lt]; omega

/-- Neighbours of `v` in a part `b ≠ v.1`, as pairs (block, position). -/
lemma filter_part_eq_product {r m : ℕ} (b : Fin r) (P : Fin (r - 1) × Fin m → Prop)
    [DecidablePred P] :
    #({u : XV r m | u.1 = b ∧ P u.2} : Finset _) = #({w | P w} : Finset _) := by
  have : ({u : XV r m | u.1 = b ∧ P u.2} : Finset _) = {b} ×ˢ ({w | P w} : Finset _) := by
    ext ⟨j, w⟩; simp
    exact ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩
  rw [this, card_product, card_singleton, one_mul]

lemma card_block_split {r m : ℕ} (i : Fin (r - 1)) (C : Fin m → Prop) [DecidablePred C] :
    #({w : Fin (r - 1) × Fin m | w.1 ≠ i ∨ C w.2} : Finset _) = (r - 2) * m + #{p | C p} := by
  have h1 : ({w : Fin (r - 1) × Fin m | w.1 ≠ i ∨ C w.2} : Finset _) =
      (univ.erase i) ×ˢ (univ : Finset (Fin m)) ∪ {i} ×ˢ ({p | C p} : Finset _) := by
    ext ⟨a, p⟩
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_product, mem_erase, ne_eq,
      and_true, mem_singleton]
    by_cases ha : a = i <;> simp [ha]
  have hd : Disjoint ((univ.erase i) ×ˢ (univ : Finset (Fin m)))
      ({i} ×ˢ ({p | C p} : Finset _)) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, p⟩ h1 h2
    simp only [mem_product, mem_erase, mem_singleton] at h1 h2
    exact h1.1.1 h2.1
  rw [h1, card_union_of_disjoint hd, card_product, card_product, card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin, card_univ, Fintype.card_fin, card_singleton, one_mul]
  congr 1

/-- Every vertex has `(r - 2) m + q` neighbours in each other part. -/
lemma xGraph_degTo {r m q : ℕ} (hq : q ≤ m) (v : XV r m) {b : Fin r} (hb : b ≠ v.1) :
    #({u : XV r m | u.1 = b ∧ (xGraph r m q).Adj v u} : Finset _) = (r - 2) * m + q := by
  have hrw : ({u : XV r m | u.1 = b ∧ (xGraph r m q).Adj v u} : Finset _) =
      ({u : XV r m | u.1 = b ∧ (u.2.1 ≠ v.2.1 ∨
        (if v.1 < b then cycLt m q v.2.2 u.2.2 else cycLt m q u.2.2 v.2.2))} : Finset _) := by
    ext u
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨rfl, -, h⟩
      exact ⟨rfl, h.imp Ne.symm id⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, Ne.symm hb, h.imp Ne.symm id⟩
  rw [hrw, filter_part_eq_product b
    (fun w => w.1 ≠ v.2.1 ∨ (if v.1 < b then cycLt m q v.2.2 w.2 else cycLt m q w.2 v.2.2)),
    card_block_split (r := r) v.2.1
      (fun p => if v.1 < b then cycLt m q v.2.2 p else cycLt m q p v.2.2)]
  congr 1
  split_ifs
  · exact card_cycLt_right hq _
  · exact card_cycLt_left hq _

lemma xGraph_degTo' {r m q : ℕ} (hq : q ≤ m) (v : XV r m) {b : Fin r} (hb : b ≠ v.1) :
    #({u : XV r m | (xGraph r m q).Adj v u ∧ u.1 = b} : Finset _) = (r - 2) * m + q := by
  rw [← xGraph_degTo hq v hb]; congr 1; ext u; simp [and_comm]

/-- Inside the block of `v`, `v` has `q` neighbours in each other part. -/
lemma xH_degTo {r m q : ℕ} (hq : q ≤ m) (v : XV r m) {b : Fin r} (hb : b ≠ v.1) :
    #({u : XV r m | u.1 = b ∧ (xH r m q).Adj v u} : Finset _) = q := by
  have hrw : ({u : XV r m | u.1 = b ∧ (xH r m q).Adj v u} : Finset _) =
      ({u : XV r m | u.1 = b ∧ (u.2.1 = v.2.1 ∧
        (if v.1 < b then cycLt m q v.2.2 u.2.2 else cycLt m q u.2.2 v.2.2))} : Finset _) := by
    ext u
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨rfl, ⟨-, h⟩, hb'⟩
      refine ⟨rfl, hb'.symm, ?_⟩
      rcases h with h | h
      · exact absurd hb' h
      · exact h
    · rintro ⟨rfl, hblk, h⟩
      exact ⟨rfl, ⟨Ne.symm hb, Or.inr h⟩, hblk.symm⟩
  rw [hrw, filter_part_eq_product b
    (fun w => w.1 = v.2.1 ∧ (if v.1 < b then cycLt m q v.2.2 w.2 else cycLt m q w.2 v.2.2))]
  have : ({w : Fin (r - 1) × Fin m | w.1 = v.2.1 ∧
      (if v.1 < b then cycLt m q v.2.2 w.2 else cycLt m q w.2 v.2.2)} : Finset _) =
      {v.2.1} ×ˢ ({p | if v.1 < b then cycLt m q v.2.2 p else cycLt m q p v.2.2} : Finset _) := by
    ext ⟨a, p⟩; simp
    exact ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩
  rw [this, card_product, card_singleton, one_mul]
  split_ifs
  · exact card_cycLt_right hq _
  · exact card_cycLt_left hq _

/-- Total degree from the partite degrees. -/
lemma degree_eq_of_degTo {r m : ℕ} (G : SimpleGraph (XV r m)) [DecidableRel G.Adj] (d : ℕ)
    (hpart : ∀ u v, G.Adj u v → u.1 ≠ v.1) (v : XV r m)
    (hd : ∀ b, b ≠ v.1 → #({u : XV r m | u.1 = b ∧ G.Adj v u} : Finset _) = d) :
    G.degree v = (r - 1) * d := by
  rw [← card_neighborFinset_eq_degree, card_eq_sum_card_fiberwise (f := Prod.fst)
    (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  rw [← add_sum_erase _ _ (mem_univ v.1)]
  have h0 : #({a ∈ G.neighborFinset v | a.1 = v.1} : Finset _) = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro u hu h
    exact hpart v u ((mem_neighborFinset G v u).1 hu) h.symm
  rw [h0, zero_add]
  rw [sum_congr rfl (g := fun _ => d), sum_const, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin, smul_eq_mul]
  intro b hb
  rw [← hd b (ne_of_mem_erase hb)]
  congr 1; ext u; simp [and_comm]

lemma xGraph_partite {r m q : ℕ} : ∀ u v, (xGraph r m q).Adj u v → u.1 ≠ v.1 :=
  fun _ _ h => h.1

lemma xH_partite {r m q : ℕ} : ∀ u v, (xH r m q).Adj u v → u.1 ≠ v.1 :=
  fun _ _ h => h.1.1

lemma card_vert (r m : ℕ) : Fintype.card (XV r m) = r * ((r - 1) * m) := by
  simp [Fintype.card_prod]

/-- `2 e(G_q) = |V| (r - 1) ((r - 2) m + q)`. -/
lemma two_mul_card_edge_xGraph {r m q : ℕ} (hq : q ≤ m) :
    2 * #(xGraph r m q).edgeFinset = r * ((r - 1) * m) * ((r - 1) * ((r - 2) * m + q)) := by
  rw [← sum_degrees_eq_twice_card_edges]
  rw [sum_congr rfl fun v _ => degree_eq_of_degTo (xGraph r m q) _ xGraph_partite v
    fun b hb => xGraph_degTo hq v hb]
  rw [sum_const, card_univ, card_vert, smul_eq_mul]

/-- `2 e(H_q) = |V| (r - 1) q`. -/
lemma two_mul_card_edge_xH {r m q : ℕ} (hq : q ≤ m) :
    2 * #(xH r m q).edgeFinset = r * ((r - 1) * m) * ((r - 1) * q) := by
  rw [← sum_degrees_eq_twice_card_edges]
  rw [sum_congr rfl fun v _ => degree_eq_of_degTo (xH r m q) _ xH_partite v
    fun b hb => xH_degTo hq v hb]
  rw [sum_const, card_univ, card_vert, smul_eq_mul]

lemma xH_edge_subset {r m q : ℕ} : (xH r m q).edgeFinset ⊆ (xGraph r m q).edgeFinset := by
  intro e he
  rw [mem_edgeFinset] at he ⊢
  induction e using Sym2.ind with
  | _ x y => exact he.1

/-- Every `r`-clique of `G_q` contains an edge of `H_q` (two of its vertices share a block). -/
lemma clique_has_xH_edge {r m q : ℕ} (hr : 1 ≤ r) (t : Finset (XV r m))
    (ht : t ∈ (xGraph r m q).cliqueFinset r) :
    ∃ e ∈ (xH r m q).edgeFinset, e ∈ edgesIn (xGraph r m q) t := by
  have hc := mem_cliqueFinset_iff.1 ht
  have hlt : #(univ : Finset (Fin (r - 1))) < #t := by
    rw [hc.card_eq, card_univ, Fintype.card_fin]; omega
  obtain ⟨x, hx, y, hy, hxy, hb⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := fun u : XV r m => u.2.1) (fun _ _ => mem_coe.2 (mem_univ _))
  have hadj : (xGraph r m q).Adj x y := hc.1 hx hy hxy
  refine ⟨s(x, y), ?_, ?_⟩
  · rw [mem_edgeFinset, mem_edgeSet]; exact ⟨hadj, hb⟩
  · rw [mem_edgesIn]
    refine ⟨by rw [mem_edgeFinset, mem_edgeSet]; exact hadj, fun v hv => ?_⟩
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact hx
    · exact hy

end BKLOTGen
