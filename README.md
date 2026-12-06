# JSP-000455 — Exponential Upper Bound for Induced Ramsey Numbers (Lean 4)

A clean-room Lean 4 (`v4.31.0`) formalization of **Erdős's 1975 Induced Ramsey Conjecture** (`JSP-000455` in [TheJustinSunPrize/awards](https://github.com/TheJustinSunPrize/awards)), proving both the two-color exponential bound and the full multicolor exponential bound:

$$R_{\mathrm{ind}}(H; r) \le r^{1500 r k} \quad (r \ge 2,\; k \ge 1,\; |V(H)| = k),$$

and in particular for two colors ($r = 2$):

$$R_{\mathrm{ind}}(H) = R_{\mathrm{ind}}(H; 2) \le 2^{3000 k}.$$

## Mathematical Reference & Attribution

This formalization is a clean-room Lean 4 implementation of:

- **L. Aragão, M. Campos, G. Dahia, R. Filipe, and J. P. Marciano**, *An exponential upper bound for induced Ramsey numbers*, `arXiv:2509.22629` (2025), Theorem 1.1 (`stmt:multicolour`), Key Lemma (Section 6), Extension Lemma (Section 5), and Non-Janson Hypergraph Containers (Section 7).
- **M. Campos and W. Samotij**, *Towards an optimal hypergraph container lemma*, `arXiv:2408.06617` (2024), Theorem A (hardcore-measure container iteration and independent-set covering).

Original problem attribution: Erdős (1975), Deuber (1975), Erdős–Hajnal–Pósa (1975), Rödl (1973), with prior upper bounds by Kohayakawa–Prömel–Rödl (1998), Fox–Sudakov (2008), and Conlon–Fox–Sudakov (2012).

## Main Exported Theorems

All five headline results are proved in `InducedRamsey/Main.lean` and re-exported by `InducedRamsey.lean`:

| Theorem | Statement |
| --- | --- |
| `InducedRamsey.induced_ramsey_multicolor` | `∀ r k, 2 ≤ r → 1 ≤ k → ∀ H : SimpleGraph (Fin k), ∃ G : SimpleGraph (Fin (r ^ (1500 * r * k))), IsInducedRamsey G H r` |
| `InducedRamsey.inducedRamseyNumber_le_multicolor` | `∀ r k, 2 ≤ r → 1 ≤ k → ∀ H : SimpleGraph (Fin k), inducedRamseyNumber H r ≤ r ^ (1500 * r * k)` |
| `InducedRamsey.induced_ramsey_two_color` | `∀ k, 1 ≤ k → ∀ H : SimpleGraph (Fin k), ∃ G : SimpleGraph (Fin (2 ^ (3000 * k))), IsInducedRamsey G H 2` |
| `InducedRamsey.inducedRamseyNumber_two_color_le` | `∀ k, 1 ≤ k → ∀ H : SimpleGraph (Fin k), inducedRamseyNumber H 2 ≤ 2 ^ (3000 * k)` |
| `InducedRamsey.erdos_induced_ramsey_conjecture` | `∃ C : ℕ, ∀ k, 1 ≤ k → ∀ H : SimpleGraph (Fin k), ∃ N ≤ 2 ^ (C * k), ∃ G : SimpleGraph (Fin N), IsInducedRamseyEdge G H 2` |

Both edge-coloring formulations (`Sym2 V → Fin r` via `IsInducedRamsey` and `G.edgeSet → Fin r` via `IsInducedRamseyEdge`) are defined and proved equivalent in `InducedRamsey/Defs.lean`.

## Repository Architecture (8,073 Lean 4 lines)

To keep the formalization completely elementary and fast to verify without measure-theoretic overhead, the entire probability layer (binomial sampling, Erdős–Rényi $G(N, 1/2)$, conditional expectations, independence, and concentration) is built purely over finite `Finset` sums and exact integer/rational exponents (zero `MeasureTheory`, zero `Real.rpow`):

1. `InducedRamsey/Defs.lean` (814 lines) — Induced Ramsey definitions (`IsInducedRamsey`, `IsInducedRamseyEdge`, `inducedRamseyNumber`), uniform hypergraphs, induced copy hypergraphs `inducedCopies`, weighted degree `degNu`, second-moment functional `lambdaP`, the `(p, R)`-Janson property `IsJanson`, and functoriality under graph embeddings.
2. `InducedRamsey/ContainersCover.lean` (1,259 lines) — Deterministic hypergraph container cover algorithm (`containers_cover`), fingerprint extraction, and container family size/containment guarantees.
3. `InducedRamsey/ContainersHardcore.lean` (654 lines) — Finite binomial probability `probBinom`, hardcore-measure entropy/counting inequalities, and binomial splitting identities.
4. `InducedRamsey/ContainersNonJanson.lean` (1,644 lines) — Section 7 (`arXiv:2509.22629`) / Theorem A (`arXiv:2408.06617`): non-Janson hypergraph container theorem (`containers_non_janson`) bounding the probability that a random binomial set contains no large Janson subhypergraph.
5. `InducedRamsey/GraphProb.lean` (710 lines) — Uniform finite probability `graphProb` over `SimpleGraph V` ($G(N, 1/2)$), induced subgraph marginalization (`graphProb_induce`), independence of vertex neighborhoods into a fixed set `U` (`graphProb_fixed_U_nbhds_le`), and Chernoff low-degree tail bound (`graphProb_low_degree_le`).
6. `InducedRamsey/ExtensionLemma.lean` (631 lines) — Section 5 (`arXiv:2509.22629`): one-vertex extension lemma (`extension_lemma`) over `U × Bool` reducing extension failure to `containers_non_janson`.
7. `InducedRamsey/KeyLemma.lean` (1,823 lines) — Section 6 (`arXiv:2509.22629`): Lemma 6.1 (`badEvent_subset_badEventPrime`), Lemma 6.2 (`exists_janson_minus_on_sub`), Lemma 6.3 (`exists_maximal_tuple`), and the main probabilistic Key Lemma (`key_lemma`).
8. `InducedRamsey/Main.lean` (523 lines) — Claim 2.7 (`exists_minimal_subevent`), union bound over bounded graph tuples and large subsets, and the five exported theorems.
9. `InducedRamsey.lean` & `AxiomAudit.lean` — Root library re-export and `#print axioms` verification harness.

## Verification

Tested on **Lean `v4.31.0`** with official **Mathlib `v4.31.0`** (`lakefile.toml` + `lake-manifest.json`), with **0 errors**, **0 warnings**, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, and **0 custom axioms**:

```bash
lake build
lake env lean AxiomAudit.lean
```

Exact output of `lake env lean AxiomAudit.lean`:

```text
'InducedRamsey.induced_ramsey_multicolor' depends on axioms: [propext, Classical.choice, Quot.sound]
'InducedRamsey.inducedRamseyNumber_le_multicolor' depends on axioms: [propext, Classical.choice, Quot.sound]
'InducedRamsey.induced_ramsey_two_color' depends on axioms: [propext, Classical.choice, Quot.sound]
'InducedRamsey.inducedRamseyNumber_two_color_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'InducedRamsey.erdos_induced_ramsey_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Author & Disclosure

- **Author:** Lluis Eriksson (`@lluiseriksson`), Independent Researcher, Östersund, Sweden (`editor@airr.science`).
- **AI Assistance Disclosure:** This clean-room Lean 4 formalization was authored and iterated with assistance from **Google Antigravity** (AI coding agent), with every theorem machine-checked by the Lean 4.31.0 kernel against official Mathlib `v4.31.0` without inspecting any third-party Lean proofs of this result.
- **License:** Code under the MIT License (`LICENSE`); documentation under CC-BY-4.0.
