/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.CliqueProvider
public import BKLOTGen.KDecompAlg
public import BKLOT.Cor94

/-!
# Corollary 9.3 of BKLOT for `K_r`

Let `U` and `W` be disjoint vertex sets of an `(t+1)`-partite graph given by its edge set `H` and
`part : V → Fin (t+1)`. For each apex `x ∈ U` its neighbourhood `N x = N_H(x, W)` splits into the
`t` classes `nbCls H part W x i` (vertices of class `(part x).succAbove i`), all of the same size
`mx x`, in which every vertex misses at most `s` vertices of every other class. Lemma 9.1 for
`K_r` (`CSweep.lemma91Kr`) gives pairwise edge-disjoint perfect `K_t`-matchings `M x` of the
neighbourhoods; the cliques `{x} ∪ C` (`C` a clique of `M x`) then decompose the stars of the
apices together with `G_W = ⋃ M x` (`isKDecomp_apex`), and every `y ∈ W` meets at most
`(t - 1) d_H(y, U)` edges of `G_W` (**`cor93Kr`**).

`cor93Kr_of_exp` replaces the potential hypothesis by the explicit sufficient condition
`|U| · D · exp(q T) < 2^(s₁+1)` (neighbourhoods of size `≤ D`, every `y ∈ W` in at most `T` of
them). The parameter check against the paper's hierarchy is recorded in `PLAN_THEOREM_1_1.md`
(W7b): the codegree of two neighbourhoods is `O(ρ²|W|)` while the classes have size `Θ(ρ|W₁|)`,
so `q T = O_r(k ρ² |W₁|) ≪ s₁ = Θ(ρ |W₁| / r)` as soon as `ρ ≪ 1/(2^r r³ k)`.
-/

@[expose] public section

open Finset

namespace BKLOTGen

variable {V : Type*} [DecidableEq V]

/-- A finite disjoint union of edge sets with `K_r`-decompositions has one. -/
theorem HasKDecomp.biUnion {ι : Type*} [DecidableEq ι] {r : ℕ} {s : Finset ι}
    {E : ι → Finset (Sym2 V)} (h : ∀ i ∈ s, HasKDecomp r (E i))
    (hd : (s : Set ι).PairwiseDisjoint E) : HasKDecomp r (s.biUnion E) := by
  induction s using Finset.induction_on with
  | empty => simpa using HasKDecomp.empty (β := V) r
  | insert a s ha ih =>
    rw [biUnion_insert]
    refine HasKDecomp.union (h a (mem_insert_self _ _))
      (ih (fun i hi => h i (mem_insert_of_mem hi)) (hd.subset (by simp))) ?_
    rw [disjoint_biUnion_right]
    intro i hi
    exact hd (by simp) (by simp [hi]) (fun h' => ha (h' ▸ hi))

/-! ### The cliques through one apex -/

/-- The cliques `{x} ∪ f p` of the apex `x` and the `K_t`-matching `f`. -/
def apexCliques {t m : ℕ} (x : V) (f : Fin m → Fin t → V) : Finset (Finset V) :=
  univ.image fun p => insert x (univ.image (f p))

theorem mem_of_mem_kE {s : Finset V} {e : Sym2 V} (he : e ∈ kE s) {v : V} (hv : v ∈ e) : v ∈ s := by
  obtain ⟨u, hu, w, hw, -, rfl⟩ := mem_kE.1 he
  rcases Sym2.mem_iff.1 hv with rfl | rfl
  · exact hu
  · exact hw

/-- **The apex decomposition.** For a perfect `K_t`-matching `f` of disjoint classes `Wc i` not
containing `x`, the cliques `{x} ∪ f p` decompose the star of `x` into `⋃ Wc i` together with the
edges of the matching. -/
theorem isKDecomp_apex {t m : ℕ} {Wc : Fin t → Finset V} (hW : ∀ i, #(Wc i) = m)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Wc i) (Wc j)) {f : Fin m → Fin t → V}
    (hf : ∀ p i, f p i ∈ Wc i) (hinj : ∀ i, Function.Injective fun p => f p i)
    {x : V} (hx : ∀ i, x ∉ Wc i) :
    IsKDecomp (t + 1) (BKLOT.star x (univ.biUnion Wc) ∪ CSweep.cliqueEdges f)
      (apexCliques x f) := by
  -- the vertices of one clique are distinct
  have hfi : ∀ p, Function.Injective (f p) := fun p i j hij =>
    CSweep.cls_eq hdisj (hf p i) (hij ▸ hf p j)
  have hxf : ∀ p, x ∉ univ.image (f p) := fun p h => by
    obtain ⟨i, -, hi⟩ := mem_image.1 h
    exact hx i (hi ▸ hf p i)
  -- two different cliques meet only in `x`
  have hmeet : ∀ p p' z, z ∈ insert x (univ.image (f p)) → z ∈ insert x (univ.image (f p')) →
      z ≠ x → p = p' := by
    intro p p' z hz hz' hzx
    obtain ⟨i, -, rfl⟩ := mem_image.1 ((mem_insert.1 hz).resolve_left hzx)
    obtain ⟨j, -, hj⟩ := mem_image.1 ((mem_insert.1 hz').resolve_left hzx)
    have hij : j = i := CSweep.cls_eq hdisj (hf p' j) (hj ▸ hf p i)
    subst hij
    exact (hinj j hj).symm
  refine ⟨fun s hs => ?_, fun s hs s' hs' hss' => ?_, ?_⟩
  · obtain ⟨p, -, rfl⟩ := mem_image.1 hs
    rw [card_insert_of_notMem (hxf p), card_image_of_injective _ (hfi p), card_univ,
      Fintype.card_fin]
  · obtain ⟨p, -, rfl⟩ := mem_image.1 hs
    obtain ⟨p', -, rfl⟩ := mem_image.1 hs'
    refine disjoint_left.2 fun e he he' => ?_
    obtain ⟨u, hu, w, hw, huw, rfl⟩ := mem_kE.1 he
    have hu' := mem_of_mem_kE he' (Sym2.mem_mk_left u w)
    have hw' := mem_of_mem_kE he' (Sym2.mem_mk_right u w)
    by_cases hux : u = x
    · have hwx : w ≠ x := fun h => huw (hux.trans h.symm)
      exact hss' (by rw [hmeet p p' w hw hw' hwx])
    · exact hss' (by rw [hmeet p p' u hu hu' hux])
  · ext e
    simp only [apexCliques, mem_biUnion, mem_image, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨s, ⟨p, rfl⟩, he⟩
      obtain ⟨u, hu, w, hw, huw, rfl⟩ := mem_kE.1 he
      rcases mem_insert.1 hu with rfl | hu
      · obtain ⟨j, -, rfl⟩ := mem_image.1 ((mem_insert.1 hw).resolve_left (Ne.symm huw))
        exact Or.inl (BKLOT.mem_star.2 ⟨f p j, mem_biUnion.2 ⟨j, mem_univ _, hf p j⟩, rfl⟩)
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hu
        rcases mem_insert.1 hw with rfl | hw
        · exact Or.inl (BKLOT.mem_star.2 ⟨f p i, mem_biUnion.2 ⟨i, mem_univ _, hf p i⟩,
            Sym2.eq_swap⟩)
        · obtain ⟨j, -, rfl⟩ := mem_image.1 hw
          exact Or.inr (CSweep.mem_cliqueEdges.2 ⟨p, i, j, fun h => huw (h ▸ rfl), rfl⟩)
    · rintro (he | he)
      · obtain ⟨y, hy, rfl⟩ := BKLOT.mem_star.1 he
        obtain ⟨i, -, hyi⟩ := mem_biUnion.1 hy
        obtain ⟨p, rfl⟩ := CSweep.surj_of_perfect hW hf hinj i hyi
        refine ⟨_, ⟨p, rfl⟩, mem_kE_of (mem_insert_self _ _)
          (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))) ?_⟩
        exact fun h => hx i (h ▸ hyi)
      · obtain ⟨p, i, j, hij, rfl⟩ := CSweep.mem_cliqueEdges.1 he
        exact ⟨_, ⟨p, rfl⟩, mem_kE_of (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
          (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))) fun h => hij (hfi p h)⟩

/-! ### Corollary 9.3 -/

/-- The neighbours of `x` in `W` of class `(part x).succAbove i`. -/
def nbCls {t : ℕ} (H : Finset (Sym2 V)) (part : V → Fin (t + 1)) (W : Finset V) (x : V)
    (i : Fin t) : Finset V :=
  (BKLOT.nbIn H x W).filter fun y => part y = (part x).succAbove i

theorem nbCls_subset {t : ℕ} (H : Finset (Sym2 V)) (part : V → Fin (t + 1)) (W : Finset V)
    (x : V) (i : Fin t) : nbCls H part W x i ⊆ BKLOT.nbIn H x W := filter_subset _ _

theorem nbCls_disj {t : ℕ} (H : Finset (Sym2 V)) (part : V → Fin (t + 1)) (W : Finset V)
    (x : V) (i j : Fin t) (hij : i ≠ j) : Disjoint (nbCls H part W x i) (nbCls H part W x j) := by
  refine disjoint_left.2 fun y hi hj => hij ?_
  have := (mem_filter.1 hi).2.symm.trans (mem_filter.1 hj).2
  exact Fin.succAbove_right_injective this

theorem biUnion_nbCls {t : ℕ} {H : Finset (Sym2 V)} {part : V → Fin (t + 1)} {W : Finset V}
    {x : V} (hpart : ∀ y ∈ BKLOT.nbIn H x W, part y ≠ part x) :
    univ.biUnion (nbCls H part W x) = BKLOT.nbIn H x W := by
  ext y
  simp only [mem_biUnion, mem_univ, true_and, nbCls, mem_filter]
  constructor
  · rintro ⟨i, hy, -⟩; exact hy
  · intro hy
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (hpart y hy)
    exact ⟨i, hy, hi.symm⟩

/-- **Corollary 9.3 for `K_r`** (`r = t + 1`). -/
theorem cor93Kr {H : Finset (Sym2 V)} {t : ℕ} (part : V → Fin (t + 1)) {U W : Finset V}
    (hUW : Disjoint U W) (mx : V → ℕ) {s s₁ Q : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (hpart : ∀ x ∈ U, ∀ y ∈ BKLOT.nbIn H x W, part y ≠ part x)
    (hbal : ∀ x ∈ U, ∀ j, j ≠ part x → #((BKLOT.nbIn H x W).filter (part · = j)) = mx x)
    (hdense : ∀ x ∈ U, ∀ v ∈ BKLOT.nbIn H x W, ∀ j, j ≠ part x → j ≠ part v →
      #((BKLOT.nbIn H x W).filter fun y => part y = j ∧ s(v, y) ∉ H) ≤ s)
    (hQ : 0 < Q) (hm : ∀ x ∈ U, 2 * (t - 1) * (s + s₁ + Q) ≤ mx x)
    (hcodeg : ∀ x ∈ U, ∀ x' ∈ U, x ≠ x' →
      2 ^ (t - 1) * (1 / (Q : ℝ)) * (BKLOT.codeg H x x' W : ℝ) ≤ q)
    (hpot : CSweep.pot (fun x => BKLOT.nbIn H x W) q ∅ U < 2 ^ (s₁ + 1)) :
    ∃ GW : Finset (Sym2 V), GW ⊆ H ∧ (∀ e ∈ GW, ∀ v ∈ e, v ∈ W) ∧
      HasKDecomp (t + 1) (U.biUnion (fun x => BKLOT.star x (BKLOT.nbIn H x W)) ∪ GW) ∧
      ∀ y T, BKLOT.dg GW y T ≤ (t - 1) * BKLOT.dg H y U := by
  classical
  set G : SimpleGraph V := SimpleGraph.fromEdgeSet (H : Set (Sym2 V)) with hG
  have hWsub : ∀ x i, nbCls H part W x i ⊆ BKLOT.nbIn H x W := fun x i => nbCls_subset H part W x i
  have hNW : ∀ x, BKLOT.nbIn H x W ⊆ W := fun x => BKLOT.nbIn_subset H x W
  have hNx : ∀ x ∈ U, ∀ y, y ∈ BKLOT.nbIn H x W ↔ ∃ i, y ∈ nbCls H part W x i := by
    intro x hx y
    rw [← biUnion_nbCls (hpart x hx), mem_biUnion]
    simp only [mem_univ, true_and]
  have hWc : ∀ x ∈ U, ∀ i, #(nbCls H part W x i) = mx x := fun x hx i =>
    hbal x hx _ (Fin.succAbove_ne _ _)
  have hdisj : ∀ x ∈ U, ∀ i j, i ≠ j → Disjoint (nbCls H part W x i) (nbCls H part W x j) :=
    fun x _ i j hij => nbCls_disj H part W x i j hij
  have hs : ∀ x ∈ U, ∀ i j, i ≠ j → ∀ v ∈ nbCls H part W x i, #{y ∈ nbCls H part W x j | ¬ G.Adj v y} ≤ s := by
    intro x hx i j hij v hv
    have hvp : part v = (part x).succAbove i := (mem_filter.1 hv).2
    refine le_trans (card_le_card fun y hy => ?_) (hdense x hx v (hWsub x i hv)
      ((part x).succAbove j) (Fin.succAbove_ne _ _) ?_)
    · obtain ⟨hyW, hna⟩ := mem_filter.1 hy
      have hyp : part y = (part x).succAbove j := (mem_filter.1 hyW).2
      refine mem_filter.2 ⟨hWsub x j hyW, hyp, fun hH => hna ?_⟩
      rw [hG, SimpleGraph.fromEdgeSet_adj]
      refine ⟨hH, fun hvy => hij ?_⟩
      rw [← hvy, hvp] at hyp
      exact Fin.succAbove_right_injective hyp
    · rw [hvp]
      exact fun h => hij (Fin.succAbove_right_injective h).symm
  obtain ⟨M, hM1, hM2⟩ := CSweep.lemma91Kr G (fun x => BKLOT.nbIn H x W) (nbCls H part W) mx (U := U) (s := s) (s₁ := s₁) (Q := Q) hq
    hNx hWc hdisj hs hQ hm hcodeg hpot
  -- basic facts on the matchings
  have hMH : ∀ x ∈ U, M x ⊆ H := by
    intro x hx e he
    obtain ⟨f, hf, hMf⟩ := hM1 x hx
    rw [hMf] at he
    obtain ⟨p, i, j, hij, rfl⟩ := CSweep.mem_cliqueEdges.1 he
    have := hf.2.2 p i j hij
    rw [hG, SimpleGraph.fromEdgeSet_adj] at this
    exact this.1
  have hMN : ∀ x ∈ U, ∀ e ∈ M x, ∀ v ∈ e, v ∈ BKLOT.nbIn H x W := by
    intro x hx e he v hv
    obtain ⟨f, hf, hMf⟩ := hM1 x hx
    rw [hMf] at he
    obtain ⟨p, i, j, hij, rfl⟩ := CSweep.mem_cliqueEdges.1 he
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact hWsub x i (hf.1 p i)
    · exact hWsub x j (hf.1 p j)
  have hxW : ∀ x ∈ U, x ∉ W := fun x hx h => disjoint_left.1 hUW hx h
  refine ⟨U.biUnion M, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, hx, he⟩ := mem_biUnion.1 he
    exact hMH x hx he
  · intro e he v hv
    obtain ⟨x, hx, he⟩ := mem_biUnion.1 he
    exact hNW x (hMN x hx e he v hv)
  · -- the decomposition
    have e : U.biUnion (fun x => BKLOT.star x (BKLOT.nbIn H x W)) ∪ U.biUnion M =
        U.biUnion fun x => BKLOT.star x (BKLOT.nbIn H x W) ∪ M x := by
      ext f
      simp only [mem_biUnion, mem_union]
      constructor
      · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
        · exact ⟨x, hx, Or.inl h⟩
        · exact ⟨x, hx, Or.inr h⟩
      · rintro ⟨x, hx, h | h⟩
        · exact Or.inl ⟨x, hx, h⟩
        · exact Or.inr ⟨x, hx, h⟩
    rw [e]
    refine HasKDecomp.biUnion (fun x hx => ?_) (fun x hx x' hx' hxx' => ?_)
    · obtain ⟨f, hf, hMf⟩ := hM1 x hx
      have h := isKDecomp_apex (hWc x hx) (hdisj x hx) hf.1 hf.2.1
        (fun i h => hxW x hx (hNW x (hWsub x i h)))
      rw [biUnion_nbCls (hpart x hx), ← hMf] at h
      exact ⟨_, h⟩
    · simp only [Function.onFun]
      have hx : x ∈ U := hx
      have hx' : x' ∈ U := hx'
      refine disjoint_left.2 fun e h1 h2 => ?_
      rcases mem_union.1 h1 with h1 | h1 <;> rcases mem_union.1 h2 with h2 | h2
      · obtain ⟨u, hu, rfl⟩ := BKLOT.mem_star.1 h1
        obtain ⟨u', hu', he⟩ := BKLOT.mem_star.1 h2
        rcases Sym2.eq_iff.1 he with ⟨h, -⟩ | ⟨h, -⟩
        · exact hxx' h
        · exact hxW x hx (h ▸ hNW x' hu')
      · obtain ⟨u, hu, rfl⟩ := BKLOT.mem_star.1 h1
        exact hxW x hx (hNW x' (hMN x' hx' _ h2 x (Sym2.mem_mk_left _ _)))
      · obtain ⟨u', hu', rfl⟩ := BKLOT.mem_star.1 h2
        exact hxW x' hx' (hNW x (hMN x hx _ h1 x' (Sym2.mem_mk_left _ _)))
      · exact disjoint_left.1 (hM2 x hx x' hx' hxx') h1 h2
  · -- the degrees
    intro y T
    have hsplit : BKLOT.nbIn (U.biUnion M) y T = U.biUnion fun x => BKLOT.nbIn (M x) y T := by
      ext z
      simp only [BKLOT.nbIn, mem_filter, mem_biUnion]
      constructor
      · rintro ⟨hz, x, hx, h⟩; exact ⟨x, hx, hz, h⟩
      · rintro ⟨x, hx, hz, h⟩; exact ⟨hz, x, hx, h⟩
    have hterm : ∀ x ∈ U, BKLOT.dg (M x) y T ≤ if y ∈ BKLOT.nbIn H x W then t - 1 else 0 := by
      intro x hx
      obtain ⟨f, hf, hMf⟩ := hM1 x hx
      split_ifs with hy
      · obtain ⟨i, hi⟩ := (hNx x hx y).1 hy
        have := CSweep.dgIn_cliqueEdges_le (hWc x hx) (hdisj x hx) hf.1 hf.2.1 hi T
        rw [← hMf] at this
        exact this
      · have := CSweep.dgIn_eq_zero (hMN x hx) hy T
        exact this.le
    calc BKLOT.dg (U.biUnion M) y T
        = #(U.biUnion fun x => BKLOT.nbIn (M x) y T) := by rw [BKLOT.dg, hsplit]
      _ ≤ ∑ x ∈ U, BKLOT.dg (M x) y T := card_biUnion_le
      _ ≤ ∑ x ∈ U, if y ∈ BKLOT.nbIn H x W then t - 1 else 0 := sum_le_sum hterm
      _ = #(U.filter fun x => y ∈ BKLOT.nbIn H x W) * (t - 1) := by
          rw [← sum_filter, sum_const, smul_eq_mul]
      _ ≤ BKLOT.dg H y U * (t - 1) := by
          refine Nat.mul_le_mul_right _ (card_le_card fun x hx => ?_)
          obtain ⟨hxU, hy⟩ := mem_filter.1 hx
          refine mem_filter.2 ⟨hxU, ?_⟩
          rw [Sym2.eq_swap]
          exact (mem_filter.1 hy).2
      _ = (t - 1) * BKLOT.dg H y U := Nat.mul_comm _ _

/-- The potential hypothesis of `cor93Kr` from explicit bounds. -/
theorem pot_lt_of_exp {H : Finset (Sym2 V)} {U W : Finset V} {q : ℝ} (hq : 0 ≤ q) {D T s₁ : ℕ}
    (hD : ∀ x ∈ U, #(BKLOT.nbIn H x W) ≤ D) (hT : ∀ y ∈ W, BKLOT.dg H y U ≤ T)
    (hexp : (#U : ℝ) * D * Real.exp (q * T) < 2 ^ (s₁ + 1)) :
    CSweep.pot (fun x => BKLOT.nbIn H x W) q ∅ U < 2 ^ (s₁ + 1) := by
  have hcnt : ∀ y, CSweep.cnt (fun x => BKLOT.nbIn H x W) U y ≤ T := by
    intro y
    unfold CSweep.cnt
    by_cases hy : y ∈ W
    · refine le_trans (card_le_card fun x hx => ?_) (hT y hy)
      obtain ⟨hxU, hyx⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨hxU, ?_⟩
      rw [Sym2.eq_swap]
      exact (mem_filter.1 hyx).2
    · have : U.filter (fun x => y ∈ BKLOT.nbIn H x W) = ∅ :=
        filter_eq_empty_iff.2 fun x _ h => hy (BKLOT.nbIn_subset H x W h)
      rw [this, card_empty]
      exact Nat.zero_le _
  have h1 := CSweep.pot_empty_le hq hD hcnt
  have h2 : (1 + q) ^ T ≤ Real.exp (q * T) := by
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp q]) T
  have h3 : (0 : ℝ) ≤ (#U : ℝ) * D := by positivity
  calc _ ≤ (#U : ℝ) * D * (1 + q) ^ T := h1
    _ ≤ (#U : ℝ) * D * Real.exp (q * T) := mul_le_mul_of_nonneg_left h2 h3
    _ < _ := hexp

end BKLOTGen
