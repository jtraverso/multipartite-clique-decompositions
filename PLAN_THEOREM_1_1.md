# Plan: Theorem 1.1 of BKLOT for `K_r`, `r ≥ 4` (and Theorem 1.2 (ii) via Montgomery)

Status file for the continuation of `bklot_general` (2026-12-02). Package local only.

## 0. Target and the key simplification

The paper proves Theorem 1.1 at the optimal density `1 - 1/(r+1)`. That needs, at two places,
the multipartite Hajnal–Szemerédi theorem (Theorem 6.2, Keevash–Mycroft / Lo–Markström):
perfect `K_{r-1}`-matchings in `(r-1)`-partite graphs of density `1 - 1/(r-1) + γ`
(transformers, Lemma 6.1; cover-down, Lemma 9.1 (ii)). Neither that theorem nor the
`K_r`-version of Haxell–Rödl (Theorem 1.5) is formalized anywhere (registry checked
2026-12-02: Haxell–Rödl only for triangles, PALOMAR-2026-10-15-000011; Pippenger–Spencer
2026-10-28-000018 is the only nibble).

For the applications that remain conditional (Theorem 1.2 (ii), Theorem 1.4 for `r ≥ 4`) only
the density `δ = 1 - 1/(10⁶ r³)` of Montgomery is needed. **Plan: prove Theorem 1.1 for `K_r`
under the extra hypothesis `1 - c_r ≤ δ`** (explicit `c_r`, e.g. `c_r = 1/(100 r²)`), exactly as
the registered `r = 3` entry assumed `3/4 ≤ δ`. At density `1 - c_r`:

* every gadget of degeneracy `d` with `d c_r < 1` embeds greedily (Lemma 5.1/5.2);
* perfect `K_t`-matchings exist by iterated Hall (`BKLOTGen/CliqueMatching.lean`, done), so
  Theorem 6.2 is not needed;
* many edge-disjoint perfect `K_t`-matchings exist (remove one, repeat), which is what the
  deterministic potential sweep of the `r = 3` engine (`Sweep.lean`) needs as "spread"
  matchings in Lemma 9.1.

Then: `Thm11 (r) : ApproxThresholdLE r η δ → 1 - c_r ≤ δ → Cor16 r δ'` (form to be fixed), and
with Haxell–Rödl for `K_r` + Montgomery (require `jtraverso/montgomery-fractional-clique-
decompositions @ c638d93`, PALOMAR-2026-11-03-000019) Theorem 1.2 (ii) and unconditional
Theorem 1.4 via `BKLOT2017General.theorem_1_4_of_cor16`.

## 1. Map of the `r = 3` engine (`triangle-decompositions-tripartite @ fd5c713`, required)

Generic (no triangle content; reusable by `require`, import `BKLOT.<File>`):

| File(s) | Content | Use for `K_r` |
|---|---|---|
| `Embedding`, `EmbeddingMany` | Lemma 5.1/5.2: greedy labelled embeddings of gadgets on `ℕ` | as is |
| `Partition71`, `PartitionSeq*`, `PartSeq*` | Prop. 7.1, Lemma 7.2 (partition sequences) — written for `Fin 3` classes but the splitting is per class | check `Fin 3` uses (1–5 per file); likely re-state for `Fin r` |
| `Reserve`, `Lemma74`, `Cor75*` | random reserves, Lemma 7.4, Cor. 7.5 | `Reserve` generic; `Lemma74`/`Cor75` use `Fin 3` (6–11 hits): redo for `Fin r` |
| `BipSpread`, `Sweep`, `Lemma91` | potential sweep (deterministic Lemma 9.1) | `Sweep` is generic in the "provider"; the provider must give perfect `K_{r-1}`-matchings instead of perfect matchings |
| `Rook`, `Routing*` | deterministic replacement of the random graph of Lemma 10.9 | as is |
| `Theta*`, `Multigraph`, `Deg*`, `Edge*`, `Excess`, `Units`, `BalArith` | §10 balancing graph for triangles (gadgets `θ`, Dickson irreducibles) | §10 must be redone: gadgets for `K_r` (Prop. 10.3–10.11) |
| `Transformer*`, `Absorber*`, `Lemma64`, `Lemma66`, `AbsTri*` | §6 for triangles | redo for `K_r` (`K_{r-1}`-matchings `F¹ₓ, F²ₓ` replace the matchings `M₁ x, M₂ x`) |
| `Reserve81`, `Prop89`, `Prop810`, `Core81*`, `Bridge81`, `Lemma81` | §8 without regularity, via fractional threshold + vendored Haxell–Rödl for triangles | redo: hypothesis = approximate threshold (`ApproxThresholdLE`), divisible removal for `K_r` (Prop. 8.9/8.10 generalize), star covers need `K_{r-1}`-matchings |
| `Lemma111*`, `Lemma112*`, `FinalAbs`, `Thm11` | §11 assembly | redo for `Fin r` |

Vendored code inside the `r = 3` entry (`BKLOT/Vendor`) is used only through that entry.

## 2. Work packages for `K_r` (in order)

1. **W1 perfect `K_t`-matchings** (density `1 - 1/(2(t-1))`): iterated Hall. **Done**
   (`BKLOTGen/CliqueMatching.lean`, `exists_perfect_clique_matching`).
2. **W2 robust version**: `q` pairwise edge-disjoint perfect `K_t`-matchings when every vertex
   misses at most `s` vertices per class and `2(t-1)(s+q) ≤ m` (remove and repeat). Gives the
   spread providers of the sweep and the `F¹ₓ, F²ₓ` of Lemma 6.1.
3. **W3 transformers (Lemma 6.1, Claim 1 and 2 for `K_r`)**: abstract construction on `ℕ`
   (like `Transformer.lean`), the two decompositions; embedding via W1/W2 + `EmbeddingMany`.
4. **W4 absorbers (Lemma 6.3–6.6 for `K_r`)**: canonical graph `M_h`, `(H, M_h)`-transformer,
   many edge-disjoint absorbers.
5. **W5 vortex (Prop. 7.1, Lemma 7.2, 7.4, Cor. 7.5 for `Fin r`)**.
6. **W6 Lemma 8.1 for `K_r`** from `ApproxThresholdLE`.
7. **W7 cover-down (Lemma 9.1, Cor. 9.3, 9.4)** via `Sweep` + W2.
8. **W8 balancing graph (§10, Lemma 10.1)** — largest piece (the `r = 3` version is ~4 500 lines).
9. **W9 assembly (Lemmas 11.1, 11.2, Theorem 1.1, Cor. 1.6 under `1 - c_r ≤ δ`)**.
10. **W10 Haxell–Rödl for `K_r`** (fractional ⇒ approximate), e.g. via Pippenger–Spencer
    (2026-10-28-000018) on the hypergraph of copies of `K_r` after a regularity-free rounding,
    or Yuster's argument; then Theorem 1.2 (ii) with Montgomery and unconditional Theorem 1.4.

Estimated size by the `r = 3` reference (22 000 lines): W3–W4 3–4 k, W5 1–2 k (mostly
re-indexing), W6 3 k, W7 1 k, W8 5–6 k, W9 3 k, W10 3–5 k lines.

## 3. Status

* Done in this package: Proposition 3.1, Section 3.2, Corollary 1.6 for `r = 3` (commit
  `d8984d3`).
* **W1 done**: `BKLOTGen.exists_perfect_clique_matching` (`CliqueMatching.lean`): `W : Fin t →
  Finset α`, `|W i| = m`, every `v ∈ W i` has at most `s` non-neighbours in `W j` (`j ≠ i`),
  `2 (t-1) s ≤ m` ⇒ `f : Fin m → Fin t → α`, `f p i ∈ W i`, injective in `p`, cliques; plus
  `perfect_clique_matching_surj`.
* **W2 done**: `BKLOTGen.exists_clique_matching_family` (`CliqueMatchings.lean`): pairwise disjoint
  `W i`, `2 (t-1) (s+q) ≤ m` ⇒ `q` pairwise edge-disjoint perfect `K_t`-matchings
  (`IsCliqueMatchingFamily`).
* **W3a done** (`TransformerKr.lean`, `KTData.transformer`): Claim 1 of Lemma 6.1 for `K_r`. For
  data `H, X, φ, Z, S, F₁, F₂` satisfying `KTData.Valid` (freshness of `Z e`, `S x`; `F₁ x` lives on
  `S x ∪ Z x` and covers it, `F₂ x` lives on and covers `S x`), `T = (A - H) ∪ B` equals
  `(A' - H') ∪ B'` (`T_eq`), is edge-disjoint from `H` and `H'`, and if the two clique families
  `fam`, `fam'` consist of `r`-sets with pairwise edge-disjoint cliques, then
  `IsKDecomp r (T ∪ H) fam` and `IsKDecomp r (T ∪ H') fam'`.
* **W3b done** (`TransformerKrDisj.lean`, `KTData.transformer_of_SValid`, axioms standard):
  under the structural conditions `KTData.SValid r` (`|Z e| = r-2`, `Z`'s and `S`'s disjoint and
  fresh, `H`/`H'` vertex-disjoint, `φ` injective on edges, `F₁ x`, `F₂ x` families of disjoint
  `(r-1)`-sets, `|C ∩ C'| ≤ 1` for `C ∈ F₁ x`, `C' ∈ F₂ x`, `Z x` independent in `F₁ x`) and
  `2 ≤ r`, `T` is an `(H, H')`-transformer with explicit `K_r`-decompositions `fam`, `fam'`.
* **Design note for W3c (Claim 2, embedding)** — found while planning: the threshold `1 - c_r`
  must not depend on `b` (the size of the graphs to be absorbed, a constant depending on `ε`).
  `T₁` (the `Z e`) has degeneracy `r + 1`, so it embeds greedily at any density `> 1 - 1/(r+1)`
  (`BKLOT.exists_labelled_embedding`). But `S x` cannot be embedded greedily as a complete
  structure (its size grows with `d_H(x) ≤ b`). Plan: choose `S x` inside `N(x) ∩ N(φ x)` (two
  constraints) with *every vertex missing at most a `4 c_r` fraction of `S x` in each class*
  (deterministic: pick `2s'` per class by averaging, then discard the vertices of large
  non-degree; or reuse the random-subset tools vendored in the `r = 3` entry, `BKLO.Bern`), note
  that `Z x` is balanced because `H` is `K_r`-divisible (`|Z x ∩ V_j| = (r-2) d_H(x, V_{j'})`),
  and get `F₂ x` and then `F₁ x` (in the graph without the edges inside `Z x` and without `F₂ x`)
  from W1/W2, which only need relative density `1 - 1/(2(r-2))`. Requires `c_r ≤ 1/(100 r)`
  or so; `|S x ∩ V_j| = s'` with `s' ≥ C r² d_H(x)`.
* Next: **W3c** as above, then W4. Original note — derive the hypotheses `h₁, h₂, h₁', h₂'` of `KTData.transformer` from
  structural conditions (`#(Z e) = r - 2`, the `Z e`, `S x` pairwise disjoint and fresh, `F₁ x`,
  `F₂ x` perfect `K_{r-1}`-matchings, edge-disjoint, `Z x` independent in `F₁ x`, `φ`
  edge-bijective with `φ x = φ y ⇒ x y ∉ H`), then Claim 2 (embedding). Original W3 spec — state on `ℕ` (like `BKLOT.Transformer`): `H` an edge set, `φ` edge-bijective
  partition-respecting identification, fresh `Z e` (`r - 2` vertices, one per class missing from
  `e`), fresh `S x` (`(r-1) s` vertices), `F¹ x` a perfect `K_{r-1}`-matching of `S x ∪ Z x` with
  `Z x` independent, `F² x` a perfect `K_{r-1}`-matching of `S x` edge-disjoint from `F¹ x`; prove
  Claim 1 (`T ∪ H` and `T ∪ φ(H)` decompose into `K_r`), then Claim 2 by `BKLOT.exists_embedding`
  (degeneracy `r + 1` part `T₁`) and W2 inside `N(x) ∩ N(φ x)` (part `T₂`, at density
  `1 - 1/(4(r-1))` or more).
