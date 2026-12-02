/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.TransformerKrDisj
public import BKLOTGen.CliqueMatching
public import BKLOT.TransformerData

/-!
# Concrete `K_r`-transformer data on `ℕ` (Lemma 6.1 of Barber–Kühn–Lo–Osthus–Taylor, Claim 2)

The input (`KInput t`, `r = t + 1`) is an `r`-partite edge set `H` on `ℕ` (classes
`c : ℕ → Fin (t + 1)`), and an identification map `φ`, with all vertices of `H` and of `φ(H)` below
`b`. The fresh vertices are

* `zc e j = b + ((t + 1) pairCode e + j)` for the edges `e` of `H` and the classes `j` missing from
  `e` (all below `zbase = b + (t + 1) b²`); `Z e` is the set of these `r - 2` vertices;
* `sc x j i = zbase + pair(x, (t + 1) i + j)` for the vertices `x` of `H`, the classes `j ≠ c x`
  and `i < m = 2 t (|H| + 1)`; `S x` is the set of these `(r - 1) m` vertices.

The fresh vertices carry the classes `j` (`cls`). The perfect `K_{r-1}`-matching `F₂ x` of `S x`
consists of the *rows* `{sc x j i : j ≠ c x}`. The perfect `K_{r-1}`-matching `F₁ x` of
`S x ∪ Z x` (`Z x = ⋃_{x ∈ e} Z e`) is obtained from the iterated Hall argument
(`exists_perfect_clique_matching`) in the auxiliary graph `Gx x` in which two vertices are
adjacent unless both lie in `Z x` or both lie in the same row: by `K_r`-divisibility of `H` the
classes of `S x ∪ Z x` have equal sizes `m + (r - 2) d_H(x) / (r - 1)`, and every vertex misses at
most `|H| + 1` vertices of another class. Hence `Z x` is independent in `F₁ x` and every clique of
`F₁ x` meets every row in at most one vertex (`GoodF₁`, `exists_good`).

Unlike the article (which needs the multipartite Hajnal–Szemerédi theorem to find `F₁ x`, `F₂ x`
inside the host graph at density `1 - 1/(r+1)`), the whole transformer is built abstractly here and
embedded afterwards greedily; its back-degeneracy is `2 (r - 1)` (`TransformerKrValid.lean`).
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen

lemma mul_add_div_eq {t p j : ℕ} (hj : j < t + 1) : ((t + 1) * p + j) / (t + 1) = p := by
  rw [Nat.mul_add_div (Nat.succ_pos t), Nat.div_eq_of_lt hj, add_zero]

lemma mul_add_mod_eq {t p j : ℕ} (hj : j < t + 1) : ((t + 1) * p + j) % (t + 1) = j := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

lemma mul_add_inj {t p j p' j' : ℕ} (hj : j < t + 1) (hj' : j' < t + 1)
    (h : (t + 1) * p + j = (t + 1) * p' + j') : p = p' ∧ j = j' := by
  refine ⟨?_, ?_⟩
  · rw [← mul_add_div_eq (p := p) hj, h, mul_add_div_eq hj']
  · rw [← mul_add_mod_eq (p := p) hj, h, mul_add_mod_eq hj']

/-- The input of a concrete `K_{t+1}`-transformer. -/
structure KInput (t : ℕ) where
  /-- The edges. -/
  H : Finset (Sym2 ℕ)
  /-- The identification map. -/
  φ : ℕ → ℕ
  /-- The classes. -/
  c : ℕ → Fin (t + 1)
  /-- A bound for the vertices of `H` and of `φ(H)`. -/
  b : ℕ

namespace KInput

variable {t : ℕ} (I : KInput t)

/-- The first code of a vertex of some `S x`. -/
def zbase : ℕ := I.b + (t + 1) * I.b ^ 2

/-- The fresh vertex of the edge `e` in the class `j`. -/
def zc (e : Sym2 ℕ) (j : Fin (t + 1)) : ℕ := I.b + ((t + 1) * pairCode e + j)

/-- The fresh vertex of `S x` in the class `j` and the row `i`. -/
def sc (x : ℕ) (j : Fin (t + 1)) (i : ℕ) : ℕ := I.zbase + Nat.pair x ((t + 1) * i + j)

/-- The number of rows of each `S x`. -/
def m : ℕ := 2 * t * (#I.H + 1)

/-- The classes of all vertices. -/
def cls (v : ℕ) : Fin (t + 1) :=
  if v < I.b then I.c v
  else if v < I.zbase then ⟨(v - I.b) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩
  else ⟨(Nat.unpair (v - I.zbase)).2 % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩

/-- The row of a vertex of some `S x`. -/
def sidx (v : ℕ) : ℕ := (Nat.unpair (v - I.zbase)).2 / (t + 1)

/-- The classes of the ends of an edge. -/
def ecls (e : Sym2 ℕ) : Finset (Fin (t + 1)) := e.toFinset.image I.c

/-- The `r - 2` fresh vertices of an edge. -/
def Z (e : Sym2 ℕ) : Finset ℕ := (univ.filter fun j => j ∉ I.ecls e).image (I.zc e)

/-- The row `i` of `S x`. -/
def row (x i : ℕ) : Finset ℕ := (univ.erase (I.c x)).image fun j => I.sc x j i

/-- The fresh set of a vertex. -/
def S (x : ℕ) : Finset ℕ := (range I.m).biUnion (I.row x)

/-- The fresh vertices of the edges at `x`. -/
def Zx (x : ℕ) : Finset ℕ := (I.H.filter (x ∈ ·)).biUnion I.Z

/-- The vertices of `Z x` in the class `j`. -/
def Zpart (x : ℕ) (j : Fin (t + 1)) : Finset ℕ :=
  (I.H.filter fun e => x ∈ e ∧ j ∉ I.ecls e).image fun e => I.zc e j

/-- The vertices of `S x ∪ Z x` in the class `j`. -/
def Wset (x : ℕ) (j : Fin (t + 1)) : Finset ℕ := (range I.m).image (I.sc x j) ∪ I.Zpart x j

/-! ### Codes -/

lemma zc_inj {e e' : Sym2 ℕ} {j j' : Fin (t + 1)} (h : I.zc e j = I.zc e' j') :
    e = e' ∧ j = j' := by
  unfold zc at h
  obtain ⟨h1, h2⟩ := mul_add_inj j.2 j'.2 (Nat.add_left_cancel h)
  exact ⟨pairCode_injective h1, Fin.ext h2⟩

lemma sc_inj {x x' i i' : ℕ} {j j' : Fin (t + 1)} (h : I.sc x j i = I.sc x' j' i') :
    x = x' ∧ j = j' ∧ i = i' := by
  unfold sc at h
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 (Nat.add_left_cancel h)
  obtain ⟨h3, h4⟩ := mul_add_inj j.2 j'.2 h2
  exact ⟨h1, Fin.ext h4, h3⟩

lemma b_le_zc (e : Sym2 ℕ) (j : Fin (t + 1)) : I.b ≤ I.zc e j := by
  unfold zc; omega

lemma zbase_le_sc (x : ℕ) (j : Fin (t + 1)) (i : ℕ) : I.zbase ≤ I.sc x j i := by
  unfold sc; omega

lemma b_le_zbase : I.b ≤ I.zbase := by
  unfold zbase; omega

lemma b_le_sc (x : ℕ) (j : Fin (t + 1)) (i : ℕ) : I.b ≤ I.sc x j i :=
  I.b_le_zbase.trans (I.zbase_le_sc x j i)

lemma zc_lt_zbase {e : Sym2 ℕ} (he : ∀ v ∈ e, v < I.b) (j : Fin (t + 1)) :
    I.zc e j < I.zbase := by
  have hp : pairCode e < I.b ^ 2 := by
    induction e using Sym2.ind with
    | _ x y => exact pairCode_lt (he x (Sym2.mem_mk_left x y)) (he y (Sym2.mem_mk_right x y))
  have h1 : (t + 1) * (pairCode e + 1) ≤ (t + 1) * I.b ^ 2 := Nat.mul_le_mul_left _ hp
  have h2 : (t + 1) * (pairCode e + 1) = (t + 1) * pairCode e + (t + 1) := by ring
  have h3 := j.2
  unfold zc zbase
  omega

lemma cls_of_lt {v : ℕ} (hv : v < I.b) : I.cls v = I.c v := by
  unfold cls
  rw [if_pos hv]

lemma cls_zc {e : Sym2 ℕ} (he : ∀ v ∈ e, v < I.b) (j : Fin (t + 1)) : I.cls (I.zc e j) = j := by
  unfold cls
  rw [if_neg (not_lt.2 (I.b_le_zc e j)), if_pos (I.zc_lt_zbase he j)]
  apply Fin.ext
  show (I.zc e j - I.b) % (t + 1) = j
  unfold zc
  rw [Nat.add_sub_cancel_left, mul_add_mod_eq j.2]

lemma cls_sc (x : ℕ) (j : Fin (t + 1)) (i : ℕ) : I.cls (I.sc x j i) = j := by
  unfold cls
  rw [if_neg (not_lt.2 (I.b_le_sc x j i)), if_neg (not_lt.2 (I.zbase_le_sc x j i))]
  apply Fin.ext
  show (Nat.unpair (I.sc x j i - I.zbase)).2 % (t + 1) = j
  unfold sc
  rw [Nat.add_sub_cancel_left, Nat.unpair_pair, mul_add_mod_eq j.2]

lemma sidx_sc (x : ℕ) (j : Fin (t + 1)) (i : ℕ) : I.sidx (I.sc x j i) = i := by
  unfold sidx sc
  rw [Nat.add_sub_cancel_left, Nat.unpair_pair, mul_add_div_eq j.2]

/-! ### Membership -/

lemma mem_Z {e : Sym2 ℕ} {v : ℕ} : v ∈ I.Z e ↔ ∃ j, j ∉ I.ecls e ∧ I.zc e j = v := by
  unfold Z
  rw [mem_image]
  simp only [mem_filter, mem_univ, true_and]

lemma mem_row {x i v : ℕ} : v ∈ I.row x i ↔ ∃ j, j ≠ I.c x ∧ I.sc x j i = v := by
  unfold row
  rw [mem_image]
  simp only [mem_erase, mem_univ, and_true]

lemma mem_S {x v : ℕ} : v ∈ I.S x ↔ ∃ i < I.m, ∃ j, j ≠ I.c x ∧ I.sc x j i = v := by
  unfold S
  rw [mem_biUnion]
  simp only [mem_range, mem_row]

lemma mem_Zx {x v : ℕ} :
    v ∈ I.Zx x ↔ ∃ e ∈ I.H, x ∈ e ∧ ∃ j, j ∉ I.ecls e ∧ I.zc e j = v := by
  unfold Zx
  rw [mem_biUnion]
  simp only [mem_filter, mem_Z, and_assoc]

lemma mem_Zpart {x v : ℕ} {j : Fin (t + 1)} :
    v ∈ I.Zpart x j ↔ ∃ e ∈ I.H, x ∈ e ∧ j ∉ I.ecls e ∧ I.zc e j = v := by
  unfold Zpart
  rw [mem_image]
  simp only [mem_filter, and_assoc]

lemma mem_Wset {x v : ℕ} {j : Fin (t + 1)} :
    v ∈ I.Wset x j ↔ (∃ i < I.m, I.sc x j i = v) ∨ v ∈ I.Zpart x j := by
  unfold Wset
  rw [mem_union, mem_image]
  simp only [mem_range]

lemma mem_ecls {e : Sym2 ℕ} {x : ℕ} (hx : x ∈ e) : I.c x ∈ I.ecls e :=
  mem_image.2 ⟨x, Sym2.mem_toFinset.2 hx, rfl⟩

lemma card_Z_le (e : Sym2 ℕ) : #(I.Z e) ≤ t + 1 :=
  card_image_le.trans ((card_filter_le _ _).trans (by simp))

/-! ### Validity of the input -/

/-- The input is valid: `H` is an `r`-partite `K_r`-divisible edge set below `b`, `φ` preserves
classes, `H` and `φ(H)` are vertex-disjoint and `φ` is injective on the edges of `H`. -/
structure Valid : Prop where
  two_le : 2 ≤ t
  lt_b : ∀ e ∈ I.H, ∀ v ∈ e, v < I.b
  φlt_b : ∀ e ∈ I.H, ∀ v ∈ e, I.φ v < I.b
  cross : ∀ x y, s(x, y) ∈ I.H → I.c x ≠ I.c y
  φc : ∀ e ∈ I.H, ∀ v ∈ e, I.c (I.φ v) = I.c v
  HH' : ∀ e ∈ I.H, ∀ e' ∈ I.H, ∀ v ∈ e, v ∉ e'.map I.φ
  φinj : ∀ e ∈ I.H, ∀ e' ∈ I.H, e.map I.φ = e'.map I.φ → e = e'
  div : ∀ x ∈ supp I.H, ∀ j j', j ≠ I.c x → j' ≠ I.c x →
    #(I.H.filter fun e => x ∈ e ∧ j ∈ I.ecls e) = #(I.H.filter fun e => x ∈ e ∧ j' ∈ I.ecls e)

variable {I}

lemma Zx_lt (hv : I.Valid) {x v : ℕ} (h : v ∈ I.Zx x) : v < I.zbase := by
  obtain ⟨e, he, -, j, -, rfl⟩ := I.mem_Zx.1 h
  exact I.zc_lt_zbase (hv.lt_b e he) j

lemma zbase_le_of_S {x v : ℕ} (h : v ∈ I.S x) : I.zbase ≤ v := by
  obtain ⟨i, -, j, -, rfl⟩ := I.mem_S.1 h
  exact I.zbase_le_sc x j i

lemma Zpart_sub_Zx {x : ℕ} {j : Fin (t + 1)} : I.Zpart x j ⊆ I.Zx x := by
  intro v hv
  obtain ⟨e, he, hxe, hj, rfl⟩ := I.mem_Zpart.1 hv
  exact I.mem_Zx.2 ⟨e, he, hxe, j, hj, rfl⟩

lemma cls_Zpart (hv : I.Valid) {x v : ℕ} {j : Fin (t + 1)} (h : v ∈ I.Zpart x j) :
    I.cls v = j := by
  obtain ⟨e, he, -, -, rfl⟩ := I.mem_Zpart.1 h
  exact I.cls_zc (hv.lt_b e he) j

lemma cls_Wset (hv : I.Valid) {x v : ℕ} {j : Fin (t + 1)} (h : v ∈ I.Wset x j) :
    I.cls v = j := by
  rcases I.mem_Wset.1 h with ⟨i, -, rfl⟩ | h
  · exact I.cls_sc x j i
  · exact cls_Zpart hv h

lemma Wset_sub {x : ℕ} {j : Fin (t + 1)} (hj : j ≠ I.c x) : I.Wset x j ⊆ I.S x ∪ I.Zx x := by
  intro v h
  rcases I.mem_Wset.1 h with ⟨i, hi, rfl⟩ | h
  · exact mem_union_left _ (I.mem_S.2 ⟨i, hi, j, hj, rfl⟩)
  · exact mem_union_right _ (Zpart_sub_Zx h)

lemma mem_Wset_cls (hv : I.Valid) {x v : ℕ} (h : v ∈ I.S x ∪ I.Zx x) :
    I.cls v ≠ I.c x ∧ v ∈ I.Wset x (I.cls v) := by
  rcases mem_union.1 h with h | h
  · obtain ⟨i, hi, j, hj, rfl⟩ := I.mem_S.1 h
    rw [I.cls_sc]
    exact ⟨hj, I.mem_Wset.2 (Or.inl ⟨i, hi, rfl⟩)⟩
  · obtain ⟨e, he, hxe, j, hj, rfl⟩ := I.mem_Zx.1 h
    rw [I.cls_zc (hv.lt_b e he)]
    exact ⟨fun h' => hj (h' ▸ I.mem_ecls hxe), I.mem_Wset.2 (Or.inr (I.mem_Zpart.2 ⟨e, he, hxe, hj, rfl⟩))⟩

lemma card_Wset (hv : I.Valid) (x : ℕ) (j : Fin (t + 1)) :
    #(I.Wset x j) = I.m + #(I.H.filter fun e => x ∈ e ∧ j ∉ I.ecls e) := by
  have hd : Disjoint ((range I.m).image (I.sc x j)) (I.Zpart x j) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨i, -, rfl⟩ := mem_image.1 h1
    exact absurd (Zx_lt hv (Zpart_sub_Zx h2)) (not_lt.2 (I.zbase_le_sc x j i))
  unfold Wset
  rw [card_union_of_disjoint hd, card_image_of_injective _ (fun i i' h => (I.sc_inj h).2.2),
    card_range, Zpart, card_image_of_injOn (fun e _ e' _ h => (I.zc_inj h).1)]

lemma card_filter_not (hv : I.Valid) {x : ℕ} (hx : x ∈ supp I.H) {j j' : Fin (t + 1)}
    (hj : j ≠ I.c x) (hj' : j' ≠ I.c x) :
    #(I.H.filter fun e => x ∈ e ∧ j ∉ I.ecls e) = #(I.H.filter fun e => x ∈ e ∧ j' ∉ I.ecls e) := by
  have key : ∀ k : Fin (t + 1), #(I.H.filter fun e => x ∈ e ∧ k ∈ I.ecls e) +
      #(I.H.filter fun e => x ∈ e ∧ k ∉ I.ecls e) = #(I.H.filter (x ∈ ·)) := by
    intro k
    rw [← card_filter_add_card_filter_not (s := I.H.filter (x ∈ ·)) (fun e => k ∈ I.ecls e),
      filter_filter, filter_filter]
  have h1 := key j
  have h2 := key j'
  have h3 := hv.div x hx j j' hj hj'
  omega

/-! ### The auxiliary graph and the perfect `K_{r-1}`-matching `F₁ x` -/

variable (I)

/-- Two vertices are adjacent unless they are equal, both in `Z x`, or both in the same row. -/
def Gx (x : ℕ) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ ¬ (u ∈ I.Zx x ∧ v ∈ I.Zx x) ∧ ¬ (u ∈ I.S x ∧ v ∈ I.S x ∧ I.sidx u = I.sidx v)
  symm := ⟨fun u v h => ⟨h.1.symm, fun h' => h.2.1 ⟨h'.2, h'.1⟩,
    fun h' => h.2.2 ⟨h'.2.1, h'.1, h'.2.2.symm⟩⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

/-- The properties of the perfect `K_{r-1}`-matching `F₁ x` of `S x ∪ Z x`. -/
structure GoodF₁ (x : ℕ) (F : Finset (Finset ℕ)) : Prop where
  sub : ∀ C ∈ F, C ⊆ I.S x ∪ I.Zx x
  cov : ∀ v ∈ I.S x ∪ I.Zx x, ∃ C ∈ F, v ∈ C
  card : ∀ C ∈ F, #C = t
  disj : ∀ C ∈ F, ∀ C' ∈ F, C ≠ C' → Disjoint C C'
  rowle : ∀ C ∈ F, ∀ i, #(C ∩ I.row x i) ≤ 1
  zindep : ∀ C ∈ F, ∀ u ∈ C, ∀ v ∈ C, u ∈ I.Zx x → v ∈ I.Zx x → u = v
  clsne : ∀ C ∈ F, ∀ u ∈ C, I.cls u ≠ I.c x
  clsinj : ∀ C ∈ F, ∀ u ∈ C, ∀ v ∈ C, I.cls u = I.cls v → u = v

variable {I}

lemma nonadj_sub (hv : I.Valid) {x : ℕ} {j j' : Fin (t + 1)} (hjj : j ≠ j') {v : ℕ}
    (hvW : v ∈ I.Wset x j) [DecidablePred fun y => ¬ (I.Gx x).Adj v y] :
    (I.Wset x j').filter (fun y => ¬ (I.Gx x).Adj v y) ⊆ I.Zpart x j' ∪ {I.sc x j' (I.sidx v)} := by
  intro y hy
  rw [mem_filter] at hy
  obtain ⟨hyW, hna⟩ := hy
  rw [mem_union, mem_singleton]
  by_cases hyZ : y ∈ I.Zpart x j'
  · exact Or.inl hyZ
  · right
    obtain ⟨i, -, rfl⟩ := (I.mem_Wset.1 hyW).resolve_right hyZ
    have hne : v ≠ I.sc x j' i := fun h => hjj (by rw [← cls_Wset hv hvW, h, I.cls_sc])
    have hyZx : I.sc x j' i ∉ I.Zx x := fun h =>
      (not_lt.2 (I.zbase_le_sc x j' i)) (Zx_lt hv h)
    by_contra hneq
    apply hna
    refine ⟨hne, fun h => hyZx h.2, fun h => hneq ?_⟩
    rw [h.2.2, I.sidx_sc]

theorem exists_good (hv : I.Valid) {x : ℕ} (hx : x ∈ supp I.H) : ∃ F, I.GoodF₁ x F := by
  classical
  have ht : 0 < t := by have := hv.two_le; omega
  let N := #(I.H.filter fun e => x ∈ e ∧ (I.c x).succAbove ⟨0, ht⟩ ∉ I.ecls e)
  let W : Fin t → Finset ℕ := fun i => I.Wset x ((I.c x).succAbove i)
  have hW : ∀ i, #(W i) = I.m + N := fun i => by
    simp only [W, N]
    rw [card_Wset hv, card_filter_not hv hx (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)]
  have hs : ∀ i j : Fin t, i ≠ j → ∀ v ∈ W i, #{y ∈ W j | ¬ (I.Gx x).Adj v y} ≤ #I.H + 1 := by
    intro i j hij v hvW
    have hne : (I.c x).succAbove i ≠ (I.c x).succAbove j :=
      fun h => hij (Fin.succAbove_right_injective h)
    refine (card_le_card (nonadj_sub hv hne hvW)).trans ((card_union_le _ _).trans ?_)
    rw [card_singleton]
    exact Nat.add_le_add_right (card_image_le.trans (card_filter_le _ _)) 1
  have hm : 2 * (t - 1) * (#I.H + 1) ≤ I.m + N := by
    unfold m
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.sub_le t 1))).trans
      (Nat.le_add_right _ _)
  obtain ⟨f, h1, h2, h3⟩ := exists_perfect_clique_matching (G := I.Gx x) W hW hs hm
  have hcls : ∀ p i, I.cls (f p i) = (I.c x).succAbove i := fun p i => cls_Wset hv (h1 p i)
  -- two vertices of one clique are equal or adjacent
  have hadj : ∀ p a a', f p a ≠ f p a' → (I.Gx x).Adj (f p a) (f p a') := by
    intro p a a' hne
    by_cases haa : a = a'
    · exact absurd (by rw [haa]) hne
    · exact h3 p a a' haa
  refine ⟨univ.image fun p => univ.image fun i => f p i, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro C hC
    obtain ⟨p, -, rfl⟩ := mem_image.1 hC
    intro v hv'
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv'
    exact Wset_sub (Fin.succAbove_ne _ _) (h1 p i)
  · intro v hv'
    obtain ⟨hne, hvW⟩ := mem_Wset_cls hv hv'
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
    have hvW' : v ∈ W i := by simp only [W]; rw [hi]; exact hvW
    obtain ⟨p, hp⟩ := perfect_clique_matching_surj hW h1 h2 i hvW'
    exact ⟨_, mem_image.2 ⟨p, mem_univ _, rfl⟩, mem_image.2 ⟨i, mem_univ _, hp⟩⟩
  · intro C hC
    obtain ⟨p, -, rfl⟩ := mem_image.1 hC
    rw [card_image_of_injective _ (fun a a' h => by
      by_contra hne
      exact (h3 p a a' hne).1 h), card_univ, Fintype.card_fin]
  · intro C hC C' hC' hCC
    obtain ⟨p, -, rfl⟩ := mem_image.1 hC
    obtain ⟨p', -, rfl⟩ := mem_image.1 hC'
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨a, -, rfl⟩ := mem_image.1 hv₁
    obtain ⟨a', -, ha'⟩ := mem_image.1 hv₂
    have haa : a' = a := Fin.succAbove_right_injective (by rw [← hcls p' a', ← hcls p a, ha'])
    subst haa
    exact hCC (by rw [h2 a' ha'])
  · intro C hC i
    obtain ⟨p, -, rfl⟩ := mem_image.1 hC
    refine card_le_one.2 fun u hu v hv' => ?_
    rw [mem_inter] at hu hv'
    obtain ⟨a, -, rfl⟩ := mem_image.1 hu.1
    obtain ⟨a', -, rfl⟩ := mem_image.1 hv'.1
    by_contra hne
    have hS : ∀ w, w ∈ I.row x i → w ∈ I.S x ∪ I.Zx x → w ∈ I.S x := by
      intro w hw hw'
      rcases mem_union.1 hw' with h | h
      · exact h
      · obtain ⟨j, -, rfl⟩ := I.mem_row.1 hw
        exact absurd (Zx_lt hv h) (not_lt.2 (I.zbase_le_sc x j i))
    have hsid : ∀ w, w ∈ I.row x i → I.sidx w = i := by
      intro w hw
      obtain ⟨j, -, rfl⟩ := I.mem_row.1 hw
      exact I.sidx_sc x j i
    refine (hadj p a a' hne).2.2 ⟨hS _ hu.2 (Wset_sub (Fin.succAbove_ne _ _) (h1 p a)),
      hS _ hv'.2 (Wset_sub (Fin.succAbove_ne _ _) (h1 p a')), ?_⟩
    rw [hsid _ hu.2, hsid _ hv'.2]
  · intro C hC u hu v hv' huZ hvZ
    obtain ⟨p, -, rfl⟩ := mem_image.1 hC
    obtain ⟨a, -, rfl⟩ := mem_image.1 hu
    obtain ⟨a', -, rfl⟩ := mem_image.1 hv'
    by_contra hne
    exact (hadj p a a' hne).2.1 ⟨huZ, hvZ⟩
  · intro C hC u hu
    obtain ⟨p, -, rfl⟩ := mem_image.1 hC
    obtain ⟨a, -, rfl⟩ := mem_image.1 hu
    rw [hcls]
    exact Fin.succAbove_ne _ _
  · intro C hC u hu v hv' huv
    obtain ⟨p, -, rfl⟩ := mem_image.1 hC
    obtain ⟨a, -, rfl⟩ := mem_image.1 hu
    obtain ⟨a', -, rfl⟩ := mem_image.1 hv'
    rw [hcls, hcls] at huv
    rw [Fin.succAbove_right_injective huv]

variable (I)

open Classical in
/-- The perfect `K_{r-1}`-matching of `S x ∪ Z x`. -/
noncomputable def F₁ (x : ℕ) : Finset (Finset ℕ) :=
  if h : ∃ F, I.GoodF₁ x F then h.choose else ∅

/-- The perfect `K_{r-1}`-matching of `S x` by rows. -/
def F₂ (x : ℕ) : Finset (Finset ℕ) := (range I.m).image (I.row x)

/-- The concrete transformer data. -/
noncomputable def toKT : KTData ℕ := ⟨I.H, supp I.H, I.φ, I.Z, I.S, I.F₁, I.F₂⟩

variable {I}

lemma F₁_good (hv : I.Valid) {x : ℕ} (hx : x ∈ supp I.H) : I.GoodF₁ x (I.F₁ x) := by
  have h : ∃ F, I.GoodF₁ x F := exists_good hv hx
  rw [F₁, dif_pos h]
  exact h.choose_spec

end KInput

end BKLOTGen
