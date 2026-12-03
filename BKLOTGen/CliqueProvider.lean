/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.CliqueMatchings
public import BKLOTGen.CliqueSweep

/-!
# Spread perfect `K_t`-matchings from W2, and Lemma 9.1 of BKLOT for `K_r`

For an apex `x` whose neighbourhood `N x` is split into `t` disjoint classes `Wx x i` of size
`mx x`, in which every vertex misses at most `s` vertices of every other class, and for used edges
`F` meeting every vertex at most `s₁` times inside `N x`, the graph `H - F` still misses at most
`s + s₁` vertices per class, so W2 (`BKLOTGen.exists_clique_matching_family`) gives `Q` pairwise
edge-disjoint perfect `K_t`-matchings of `N x` avoiding `F` as soon as
`2 (t - 1) (s + s₁ + Q) ≤ mx x`. Their edge sets are pairwise disjoint, so for every nonnegative
weight one of them has weight at most `1/Q` of the total: this is a provider
(`CSweep.CProvider`) with `L = t - 1`, `β = 1/Q` (`cprovider_of_W2`). With the sweep
(`CSweep.sweep`) this gives **Lemma 9.1 for `K_r`** (`t = r - 1`, `lemma91Kr`): edge-disjoint
perfect `K_{r-1}`-matchings of all the neighbourhoods, under the density hypothesis
`1 - c_r ≤ δ` in place of the multipartite Hajnal–Szemerédi theorem.
-/

@[expose] public section

open Finset

namespace BKLOTGen.CSweep

variable {V : Type*} [DecidableEq V]

/-- The edges of the cliques `f p` (`p < m`) of a `K_t`-matching. -/
def cliqueEdges {t m : ℕ} (f : Fin m → Fin t → V) : Finset (Sym2 V) :=
  (univ.filter fun c : Fin m × Fin t × Fin t => c.2.1 ≠ c.2.2).image
    fun c => s(f c.1 c.2.1, f c.1 c.2.2)

theorem mem_cliqueEdges {t m : ℕ} {f : Fin m → Fin t → V} {e : Sym2 V} :
    e ∈ cliqueEdges f ↔ ∃ p i j, i ≠ j ∧ s(f p i, f p j) = e := by
  unfold cliqueEdges
  simp only [mem_image, mem_filter, mem_univ, true_and, Prod.exists]

/-- A perfect `K_t`-matching of the classes `W i` in `H`. -/
def IsPerfectCM (H : SimpleGraph V) {t m : ℕ} (W : Fin t → Finset V) (f : Fin m → Fin t → V) :
    Prop :=
  (∀ p i, f p i ∈ W i) ∧ (∀ i, Function.Injective fun p => f p i) ∧
    ∀ p i j, i ≠ j → H.Adj (f p i) (f p j)

theorem surj_of_perfect {t m : ℕ} {W : Fin t → Finset V} (hW : ∀ i, #(W i) = m)
    {f : Fin m → Fin t → V} (hf : ∀ p i, f p i ∈ W i)
    (hinj : ∀ i, Function.Injective fun p => f p i) (i : Fin t) {y : V} (hy : y ∈ W i) :
    ∃ p, f p i = y := by
  have himg : (univ.image fun p => f p i) = W i := by
    refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
    · obtain ⟨p, -, rfl⟩ := mem_image.1 hz
      exact hf p i
    · rw [card_image_of_injective _ (hinj i), card_univ, Fintype.card_fin, hW]
  rw [← himg] at hy
  obtain ⟨p, -, hp⟩ := mem_image.1 hy
  exact ⟨p, hp⟩

/-- The class of a vertex is determined, by disjointness. -/
theorem cls_eq {t : ℕ} {W : Fin t → Finset V} (hdisj : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    {i j : Fin t} {y : V} (hi : y ∈ W i) (hj : y ∈ W j) : i = j := by
  by_contra h
  exact disjoint_left.1 (hdisj i j h) hi hj

/-- At most `t - 1` edges of a `K_t`-matching meet a vertex. -/
theorem dgIn_cliqueEdges_le {t m : ℕ} {W : Fin t → Finset V} (hW : ∀ i, #(W i) = m)
    (hdisj : ∀ i j, i ≠ j → Disjoint (W i) (W j)) {f : Fin m → Fin t → V}
    (hf : ∀ p i, f p i ∈ W i) (hinj : ∀ i, Function.Injective fun p => f p i)
    {i : Fin t} {y : V} (hy : y ∈ W i) (T : Finset V) :
    dgIn (cliqueEdges f) y T ≤ t - 1 := by
  obtain ⟨p, rfl⟩ := surj_of_perfect hW hf hinj i hy
  unfold dgIn
  have hsub : T.filter (fun z => s(f p i, z) ∈ cliqueEdges f) ⊆
      (univ.erase i).image (f p) := by
    intro z hz
    obtain ⟨p', k, l, hkl, he⟩ := mem_cliqueEdges.1 (mem_filter.1 hz).2
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hk : k = i := cls_eq hdisj (h1 ▸ hf p' k) (hf p i)
      subst hk
      have hp : p' = p := hinj k h1
      subst hp
      exact mem_image.2 ⟨l, mem_erase.2 ⟨Ne.symm hkl, mem_univ _⟩, h2⟩
    · have hl : l = i := cls_eq hdisj (h2 ▸ hf p' l) (hf p i)
      subst hl
      have hp : p' = p := hinj l h2
      subst hp
      exact mem_image.2 ⟨k, mem_erase.2 ⟨hkl, mem_univ _⟩, h1⟩
  calc _ ≤ #((univ.erase i).image (f p)) := card_le_card hsub
    _ ≤ #(univ.erase i) := card_image_le
    _ = t - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- The edge sets of a family of W2 are pairwise disjoint. -/
theorem disjoint_cliqueEdges {H : SimpleGraph V} {t m Q : ℕ} {W : Fin t → Finset V}
    (hdisj : ∀ i j, i ≠ j → Disjoint (W i) (W j)) {Fam : Fin Q → Fin m → Fin t → V}
    (hF : IsCliqueMatchingFamily H W Fam) {a b : Fin Q} (hab : a ≠ b) :
    Disjoint (cliqueEdges (Fam a)) (cliqueEdges (Fam b)) := by
  refine disjoint_left.2 fun e hea heb => ?_
  obtain ⟨p, i, j, hij, rfl⟩ := mem_cliqueEdges.1 hea
  obtain ⟨p', k, l, hkl, he⟩ := mem_cliqueEdges.1 heb
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hk : k = i := cls_eq hdisj (h1 ▸ hF.1 b p' k) (hF.1 a p i)
    have hl : l = j := cls_eq hdisj (h2 ▸ hF.1 b p' l) (hF.1 a p j)
    subst hk hl
    exact hF.2.2.2 a b hab p p' k l hkl h1.symm h2.symm
  · have hk : k = j := cls_eq hdisj (h1 ▸ hF.1 b p' k) (hF.1 a p j)
    have hl : l = i := cls_eq hdisj (h2 ▸ hF.1 b p' l) (hF.1 a p i)
    subst hk hl
    exact hF.2.2.2 a b hab p p' l k (Ne.symm hkl) h2.symm h1.symm

/-- `H` minus the edges of `F`. -/
def minusE (H : SimpleGraph V) (F : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ s(u, v) ∉ F
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun u h => H.loopless.irrefl u h.1⟩

/-- **The provider.** -/
theorem cprovider_of_W2 (H : SimpleGraph V) [DecidableRel H.Adj] {t : ℕ} (N : V → Finset V)
    (Wx : V → Fin t → Finset V) (mx : V → ℕ) {s s₁ Q : ℕ} (x : V)
    (hN : ∀ y, y ∈ N x ↔ ∃ i, y ∈ Wx x i)
    (hW : ∀ i, #(Wx x i) = mx x) (hdisj : ∀ i j, i ≠ j → Disjoint (Wx x i) (Wx x j))
    (hs : ∀ i j, i ≠ j → ∀ v ∈ Wx x i, #{y ∈ Wx x j | ¬ H.Adj v y} ≤ s)
    (hQ : 0 < Q) (hm : 2 * (t - 1) * (s + s₁ + Q) ≤ mx x) :
    CProvider N (fun x M => ∃ f : Fin (mx x) → Fin t → V, IsPerfectCM H (Wx x) f ∧
      M = cliqueEdges f) (t - 1) s₁ (1 / (Q : ℝ)) x := by
  classical
  intro F hF w hw
  have hWN : ∀ i, Wx x i ⊆ N x := fun i y hy => (hN y).2 ⟨i, hy⟩
  -- `H - F` misses at most `s + s₁` vertices per class
  have hs' : ∀ i j : Fin t, i ≠ j → ∀ v ∈ Wx x i,
      #{y ∈ Wx x j | ¬ (minusE H F).Adj v y} ≤ s + s₁ := by
    intro i j hij v hv
    have hsub : {y ∈ Wx x j | ¬ (minusE H F).Adj v y} ⊆
        {y ∈ Wx x j | ¬ H.Adj v y} ∪ (N x).filter fun z => s(v, z) ∈ F := by
      intro y hy
      obtain ⟨hyW, hna⟩ := mem_filter.1 hy
      by_cases hH : H.Adj v y
      · refine mem_union_right _ (mem_filter.2 ⟨hWN j hyW, ?_⟩)
        by_contra hF'
        exact hna ⟨hH, hF'⟩
      · exact mem_union_left _ (mem_filter.2 ⟨hyW, hH⟩)
    calc _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ ≤ s + s₁ := add_le_add (hs i j hij v hv) (hF v (hWN i hv))
  obtain ⟨Fam, hFam⟩ := exists_clique_matching_family (minusE H F) (Wx x) hW hdisj hs' Q
    (by have : 2 * (t - 1) * (s + s₁ + Q) = 2 * (t - 1) * (s + s₁ + Q) := rfl; omega)
  -- the weights
  set S : ℝ := ∑ y ∈ N x, ∑ z ∈ N x, w y z with hS
  set wa : Fin Q → ℝ := fun a => ∑ y ∈ N x, ∑ z ∈ N x, chi (s(y, z) ∈ cliqueEdges (Fam a)) * w y z
  have hsum : ∑ a, wa a ≤ S := by
    have hone : ∀ e : Sym2 V, ∑ a, chi (e ∈ cliqueEdges (Fam a)) ≤ 1 := by
      intro e
      simp only [chi]
      rw [sum_boole]
      have : #(univ.filter fun a : Fin Q => e ∈ cliqueEdges (Fam a)) ≤ 1 := by
        refine card_le_one.2 fun a ha b hb => ?_
        by_contra hab
        exact disjoint_left.1 (disjoint_cliqueEdges hdisj hFam hab) (mem_filter.1 ha).2
          (mem_filter.1 hb).2
      exact_mod_cast this
    calc ∑ a, wa a = ∑ y ∈ N x, ∑ z ∈ N x, (∑ a, chi (s(y, z) ∈ cliqueEdges (Fam a))) * w y z := by
          simp only [wa]
          rw [sum_comm]
          refine sum_congr rfl fun y _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun z _ => ?_
          rw [sum_mul]
      _ ≤ ∑ y ∈ N x, ∑ z ∈ N x, 1 * w y z :=
          sum_le_sum fun y _ => sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_right (hone _) (hw y z)
      _ = S := by simp only [one_mul, hS]
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  obtain ⟨a, ha⟩ : ∃ a, wa a ≤ 1 / (Q : ℝ) * S := by
    by_contra h
    push_neg at h
    have hlt : ∑ _a : Fin Q, 1 / (Q : ℝ) * S < ∑ a, wa a :=
      sum_lt_sum_of_nonempty ⟨⟨0, hQ⟩, mem_univ _⟩ fun a _ => h a
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have : (Q : ℝ) * (1 / Q * S) = S := by field_simp
    linarith
  refine ⟨cliqueEdges (Fam a), ⟨Fam a, ⟨fun p i => hFam.1 a p i, fun i => hFam.2.1 a i,
    fun p i j hij => (hFam.2.2.1 a p i j hij).1⟩, rfl⟩, ?_, ?_, ?_, ha⟩
  · refine disjoint_left.2 fun e he heF => ?_
    obtain ⟨p, i, j, hij, rfl⟩ := mem_cliqueEdges.1 he
    exact (hFam.2.2.1 a p i j hij).2 heF
  · intro e he v hv
    obtain ⟨p, i, j, hij, rfl⟩ := mem_cliqueEdges.1 he
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact hWN i (hFam.1 a p i)
    · exact hWN j (hFam.1 a p j)
  · intro y hy
    obtain ⟨i, hi⟩ := (hN y).1 hy
    exact dgIn_cliqueEdges_le hW hdisj (fun p i => hFam.1 a p i) (fun i => hFam.2.1 a i) hi _

theorem pot_empty_le {N : V → Finset V} {q : ℝ} (hq : 0 ≤ q) {U : Finset V} {D T : ℕ}
    (hD : ∀ x ∈ U, #(N x) ≤ D) (hT : ∀ y, cnt N U y ≤ T) :
    pot N q ∅ U ≤ #U * D * (1 + q) ^ T := by
  have h1q : (1 : ℝ) ≤ 1 + q := by linarith
  unfold pot
  calc _ ≤ ∑ x ∈ U, ∑ y ∈ N x, (1 + q) ^ T := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        have h0 : dgIn (∅ : Finset (Sym2 V)) y (N x) = 0 := by simp [dgIn]
        rw [h0, pow_zero, one_mul]
        exact pow_le_pow_right₀ h1q (hT y)
    _ ≤ ∑ x ∈ U, (D : ℝ) * (1 + q) ^ T := by
        refine sum_le_sum fun x hx => ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD x hx) (by positivity)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- **Lemma 9.1 for `K_r`** (`t = r - 1`): pairwise edge-disjoint perfect `K_t`-matchings of the
neighbourhoods of all apices, for neighbourhoods split into `t` dense classes with small pairwise
intersections, as soon as the initial potential is below `2 ^ (s₁ + 1)`. -/
theorem lemma91Kr (H : SimpleGraph V) [DecidableRel H.Adj] {t : ℕ} (N : V → Finset V)
    (Wx : V → Fin t → Finset V) (mx : V → ℕ) {U : Finset V} {s s₁ Q : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (hN : ∀ x ∈ U, ∀ y, y ∈ N x ↔ ∃ i, y ∈ Wx x i)
    (hW : ∀ x ∈ U, ∀ i, #(Wx x i) = mx x)
    (hdisj : ∀ x ∈ U, ∀ i j, i ≠ j → Disjoint (Wx x i) (Wx x j))
    (hs : ∀ x ∈ U, ∀ i j, i ≠ j → ∀ v ∈ Wx x i, #{y ∈ Wx x j | ¬ H.Adj v y} ≤ s)
    (hQ : 0 < Q) (hm : ∀ x ∈ U, 2 * (t - 1) * (s + s₁ + Q) ≤ mx x)
    (hcodeg : ∀ x ∈ U, ∀ x' ∈ U, x ≠ x' → 2 ^ (t - 1) * (1 / (Q : ℝ)) * (#(N x ∩ N x') : ℝ) ≤ q)
    (hpot : pot N q ∅ U < 2 ^ (s₁ + 1)) :
    ∃ M : V → Finset (Sym2 V), (∀ x ∈ U, ∃ f : Fin (mx x) → Fin t → V,
        IsPerfectCM H (Wx x) f ∧ M x = cliqueEdges f) ∧
      ∀ x ∈ U, ∀ x' ∈ U, x ≠ x' → Disjoint (M x) (M x') := by
  obtain ⟨M, h1, h2, -⟩ := sweep (Good := fun x M => ∃ f : Fin (mx x) → Fin t → V,
      IsPerfectCM H (Wx x) f ∧ M = cliqueEdges f) hq (by positivity)
    (fun x hx => cprovider_of_W2 H N Wx mx x (hN x hx) (hW x hx) (hdisj x hx) (hs x hx) hQ
      (hm x hx)) hcodeg U le_rfl ∅ hpot
  exact ⟨M, h1, h2⟩

end BKLOTGen.CSweep
