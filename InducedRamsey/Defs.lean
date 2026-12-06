import Mathlib

/-!
# Core Definitions and Measure / Pullback Lemmas for Induced Ramsey Numbers

This file defines:
- Induced Ramsey arrows (`IsInducedRamsey`) and induced Ramsey numbers (`inducedRamseyNumber`).
- Finite hypergraphs (`Finset (Finset V)`), induced copies hypergraphs (`inducedCopies`),
  independent sets (`IsIndepSet`), and hypergraph measures (`edgeMass`, `degNu`, `lambdaP`).
- The `(p, R)`-Janson property (`IsJanson`) and its basic monotonicity, normalization,
  and subhypergraph properties (Aragão–Campos–Dahia–Filipe–Marciano 2025, Observations 2.3–2.5).
- Pullback measures (`pullbackMeasure`) and their preservation of `edgeMass` and `lambdaP`
  (Appendix C, Lemmas C.1–C.2 and Proposition C.3).
- Existence of a Janson witness with bounded squared-degree sum (`exists_janson_bounded_degSq`,
  Appendix C.2).
-/

open scoped BigOperators
open Finset

namespace InducedRamsey

variable {V U W : Type*}

/-! ### 1. Induced Ramsey Definitions -/

/-- A graph `G` is `r`-induced-Ramsey for `H` (`G →_ind^r H`) if for every `r`-coloring of the
edges of `G`, there is a color `i : Fin r` and an induced subgraph of `G` isomorphic to `H`
all of whose edges have color `i`. -/
def IsInducedRamsey (G : SimpleGraph V) (H : SimpleGraph W) (r : ℕ) : Prop :=
  ∀ c : Sym2 V → Fin r,
    ∃ (i : Fin r) (f : W ↪ V),
      (∀ u v : W, H.Adj u v ↔ G.Adj (f u) (f v)) ∧
      (∀ u v : W, H.Adj u v → c s(f u, f v) = i)

/-- Equivalent edge-set formulation of `IsInducedRamsey`: for every `r`-coloring of `G.edgeSet`,
there is a monochromatic induced copy of `H` in `G`. -/
def IsInducedRamseyEdge (G : SimpleGraph V) (H : SimpleGraph W) (r : ℕ) : Prop :=
  ∀ c : G.edgeSet → Fin r,
    ∃ (i : Fin r) (f : W ↪ V) (hind : ∀ u v : W, H.Adj u v ↔ G.Adj (f u) (f v)),
      ∀ (u v : W) (h : H.Adj u v),
        c ⟨s(f u, f v), (hind u v).mp h⟩ = i

/-- The `Sym2 V → Fin r` and `G.edgeSet → Fin r` formulations are equivalent for `r ≥ 1`. -/
theorem isInducedRamsey_iff_edge (G : SimpleGraph V) (H : SimpleGraph W) {r : ℕ} (hr : 0 < r) :
    IsInducedRamsey G H r ↔ IsInducedRamseyEdge G H r := by
  classical
  constructor
  · intro h c
    let c' : Sym2 V → Fin r := fun e =>
      if he : e ∈ G.edgeSet then c ⟨e, he⟩ else ⟨0, hr⟩
    obtain ⟨i, f, hind, hmono⟩ := h c'
    refine ⟨i, f, hind, fun u v huv => ?_⟩
    have hmem : s(f u, f v) ∈ G.edgeSet := (hind u v).mp huv
    have := hmono u v huv
    simpa [c', hmem] using this
  · intro h c
    obtain ⟨i, f, hind, hmono⟩ := h (fun e => c e.1)
    exact ⟨i, f, hind, fun u v huv => hmono u v huv⟩

/-- The `r`-color induced Ramsey number `R_ind(H; r)` of a graph `H` on `Fin k`. -/
noncomputable def inducedRamseyNumber {k : ℕ} (H : SimpleGraph (Fin k)) (r : ℕ) : ℕ :=
  sInf {N : ℕ | ∃ G : SimpleGraph (Fin N), IsInducedRamsey G H r}

/-! ### 2. Hypergraphs, Copies, Measures, and the Janson Property -/

/-- The `k`-uniform hypergraph `I_{F, G', G}` of vertex sets `L ⊆ V` inducing a copy of `F` in
both `G'` and `G` (where `G' ≤ G` is typically a monochromatic subgraph of `G`). -/
noncomputable def inducedCopies [Fintype V] [DecidableEq V]
    {k : ℕ} (F : SimpleGraph (Fin k)) (G' G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun L : Finset V =>
    L.card = k ∧
    ∃ f : Fin k ↪ V,
      Finset.univ.image f = L ∧
      (∀ u v : Fin k, F.Adj u v ↔ G'.Adj (f u) (f v)) ∧
      (∀ u v : Fin k, F.Adj u v ↔ G.Adj (f u) (f v))

/-- A hypergraph `ℋ` is `s`-uniform if every edge has cardinality `s`. -/
def IsUniform (ℋ : Finset (Finset V)) (s : ℕ) : Prop :=
  ∀ E ∈ ℋ, E.card = s

/-- A vertex set `I` is independent in `ℋ` if it contains no edge of `ℋ`. -/
def IsIndepSet (ℋ : Finset (Finset V)) (I : Finset V) : Prop :=
  ∀ E ∈ ℋ, ¬ E ⊆ I

/-- The induced subhypergraph `ℋ[X] = {E ∈ ℋ : E ⊆ X}`. -/
def inducedHypergraph [DecidableEq V] (ℋ : Finset (Finset V)) (X : Finset V) :
    Finset (Finset V) :=
  ℋ.filter (· ⊆ X)

/-- The image of a hypergraph `ℋ` under a vertex map `π : V → U`. -/
def imageHypergraph [DecidableEq U] (π : V → U) (ℋ : Finset (Finset V)) :
    Finset (Finset U) :=
  ℋ.image (Finset.image π)

/-- Total edge mass `e(ν) = ∑_{E ∈ ℋ} ν(E)`. -/
def edgeMass (ℋ : Finset (Finset V)) (ν : Finset V → ℝ) : ℝ :=
  ∑ E ∈ ℋ, ν E

/-- Degree of a vertex subset `L` under measure `ν`: `d_ν(L) = ∑_{E ∈ ℋ, L ⊆ E} ν(E)`. -/
def degNu [DecidableEq V] (ℋ : Finset (Finset V)) (ν : Finset V → ℝ) (L : Finset V) : ℝ :=
  ∑ E ∈ ℋ.filter (L ⊆ ·), ν E

/-- The second-moment quantity `Λ_p(ν) = ∑_{|L| ≥ 2} d_ν(L)^2 p^{-|L|}`. -/
noncomputable def lambdaP [Fintype V] [DecidableEq V] (ℋ : Finset (Finset V))
    (ν : Finset V → ℝ) (p : ℝ) : ℝ :=
  ∑ L ∈ Finset.univ.filter (fun L : Finset V => 2 ≤ L.card),
    (degNu ℋ ν L) ^ 2 * (p ^ L.card)⁻¹

/-- A hypergraph `ℋ` is `(p, R)`-Janson if `R ≤ 0` or there exists a nonnegative measure `ν` on
`ℋ` with `Λ_p(ν) < e(ν)^2 / R`. -/
def IsJanson [Fintype V] [DecidableEq V] (ℋ : Finset (Finset V)) (p R : ℝ) : Prop :=
  R ≤ 0 ∨ ∃ ν : Finset V → ℝ, (∀ E ∈ ℋ, 0 ≤ ν E) ∧ lambdaP ℋ ν p < (edgeMass ℋ ν) ^ 2 / R

/-! ### 3. Basic Properties of `edgeMass`, `degNu`, `lambdaP`, and `IsJanson` -/

lemma edgeMass_nonneg {ℋ : Finset (Finset V)} {ν : Finset V → ℝ}
    (hν : ∀ E ∈ ℋ, 0 ≤ ν E) : 0 ≤ edgeMass ℋ ν :=
  Finset.sum_nonneg hν

lemma degNu_nonneg [DecidableEq V] {ℋ : Finset (Finset V)} {ν : Finset V → ℝ}
    (hν : ∀ E ∈ ℋ, 0 ≤ ν E) (L : Finset V) : 0 ≤ degNu ℋ ν L :=
  Finset.sum_nonneg fun E hE => hν E (Finset.mem_filter.mp hE).1

lemma lambdaP_nonneg [Fintype V] [DecidableEq V] {ℋ : Finset (Finset V)}
    {ν : Finset V → ℝ} {p : ℝ} (hp : 0 ≤ p) : 0 ≤ lambdaP ℋ ν p := by
  refine Finset.sum_nonneg fun L _ => ?_
  exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (pow_nonneg hp _))

lemma edgeMass_smul (ℋ : Finset (Finset V)) (c : ℝ) (ν : Finset V → ℝ) :
    edgeMass ℋ (fun E => c * ν E) = c * edgeMass ℋ ν := by
  simp [edgeMass, Finset.mul_sum]

lemma degNu_smul [DecidableEq V] (ℋ : Finset (Finset V)) (c : ℝ) (ν : Finset V → ℝ)
    (L : Finset V) :
    degNu ℋ (fun E => c * ν E) L = c * degNu ℋ ν L := by
  simp [degNu, Finset.mul_sum]

lemma lambdaP_smul [Fintype V] [DecidableEq V] (ℋ : Finset (Finset V)) (c : ℝ)
    (ν : Finset V → ℝ) (p : ℝ) :
    lambdaP ℋ (fun E => c * ν E) p = c ^ 2 * lambdaP ℋ ν p := by
  simp only [lambdaP, degNu_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  ring

lemma edgeMass_add (ℋ : Finset (Finset V)) (ν₁ ν₂ : Finset V → ℝ) :
    edgeMass ℋ (fun E => ν₁ E + ν₂ E) = edgeMass ℋ ν₁ + edgeMass ℋ ν₂ := by
  simp [edgeMass, Finset.sum_add_distrib]

lemma degNu_add [DecidableEq V] (ℋ : Finset (Finset V)) (ν₁ ν₂ : Finset V → ℝ)
    (L : Finset V) :
    degNu ℋ (fun E => ν₁ E + ν₂ E) L = degNu ℋ ν₁ L + degNu ℋ ν₂ L := by
  simp [degNu, Finset.sum_add_distrib]

lemma sum_degNu_singletons [Fintype V] [DecidableEq V] {ℋ : Finset (Finset V)} {s : ℕ}
    (hunif : IsUniform ℋ s) (ν : Finset V → ℝ) :
    ∑ v : V, degNu ℋ ν {v} = (s : ℝ) * edgeMass ℋ ν := by
  simp only [degNu, edgeMass, Finset.mul_sum]
  trans ∑ v : V, ∑ E ∈ ℋ, if v ∈ E then ν E else 0
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun E _ => ?_
    simp [Finset.singleton_subset_iff]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E hE => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun v : V => v ∈ E)).card = s := by
      have : Finset.univ.filter (fun v : V => v ∈ E) = E := by
        ext v; simp
      rw [this, hunif E hE]
    rw [hcard]

/-- Observation 2.3: `(p, R)`-Janson is monotone in `p` (upwards) and `R` (downwards). -/
lemma isJanson_mono [Fintype V] [DecidableEq V] {ℋ : Finset (Finset V)}
    {p p' R R' : ℝ} (hp : 0 < p) (hpp' : p ≤ p') (hR'R : R' ≤ R)
    (hJ : IsJanson ℋ p R) : IsJanson ℋ p' R' := by
  by_cases hR' : R' ≤ 0
  · exact Or.inl hR'
  · push Not at hR'
    have hR : 0 < R := lt_of_lt_of_le hR' hR'R
    rcases hJ with hle | ⟨ν, hν, hlam⟩
    · linarith
    · right
      refine ⟨ν, hν, ?_⟩
      have hlam_le : lambdaP ℋ ν p' ≤ lambdaP ℋ ν p := by
        refine Finset.sum_le_sum fun L _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact inv_anti₀ (pow_pos hp _) (pow_le_pow_left₀ hp.le hpp' _)
      have hdiv_le : (edgeMass ℋ ν) ^ 2 / R ≤ (edgeMass ℋ ν) ^ 2 / R' :=
        div_le_div_of_nonneg_left (sq_nonneg _) hR' hR'R
      linarith

/-- Observation 2.4: Any `(p, R)`-Janson hypergraph (with `p, R > 0`) admits a witness `ν` with
prescribed edge mass `e(ν) = y > 0`. -/
lemma isJanson_normalised [Fintype V] [DecidableEq V] {ℋ : Finset (Finset V)}
    {p R y : ℝ} (hp : 0 < p) (hR : 0 < R) (hy : 0 < y)
    (hJ : IsJanson ℋ p R) :
    ∃ ν : Finset V → ℝ, (∀ E ∈ ℋ, 0 ≤ ν E) ∧ edgeMass ℋ ν = y ∧ lambdaP ℋ ν p < y ^ 2 / R := by
  rcases hJ with hle | ⟨ν, hν, hlam⟩
  · linarith
  · have he_sq_pos : 0 < (edgeMass ℋ ν) ^ 2 / R :=
      lt_of_le_of_lt (lambdaP_nonneg hp.le) hlam
    have he_ne : edgeMass ℋ ν ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero, zero_div] at he_sq_pos
      exact lt_irrefl 0 he_sq_pos
    have he_pos : 0 < edgeMass ℋ ν :=
      lt_of_le_of_ne (edgeMass_nonneg hν) (Ne.symm he_ne)
    let c := y / edgeMass ℋ ν
    have hc_pos : 0 < c := div_pos hy he_pos
    refine ⟨fun E => c * ν E, fun E hE => mul_nonneg hc_pos.le (hν E hE), ?_, ?_⟩
    · rw [edgeMass_smul]
      dsimp [c]
      exact div_mul_cancel₀ y he_ne
    · rw [lambdaP_smul]
      have hmul : c ^ 2 * lambdaP ℋ ν p < c ^ 2 * ((edgeMass ℋ ν) ^ 2 / R) :=
        mul_lt_mul_of_pos_left hlam (sq_pos_of_pos hc_pos)
      have heq : c ^ 2 * ((edgeMass ℋ ν) ^ 2 / R) = y ^ 2 / R := by
        dsimp [c]
        field_simp [he_ne]
      linarith

/-- Observation 2.5: Being `(p, R)`-Janson is closed upwards under taking superhypergraphs. -/
lemma isJanson_of_subset [Fintype V] [DecidableEq V] {ℋ' ℋ : Finset (Finset V)}
    {p R : ℝ} (hsub : ℋ' ⊆ ℋ) (hJ : IsJanson ℋ' p R) : IsJanson ℋ p R := by
  rcases hJ with hle | ⟨ν, hν, hlam⟩
  · exact Or.inl hle
  · right
    let ν' : Finset V → ℝ := fun E => if E ∈ ℋ' then ν E else 0
    refine ⟨ν', fun E _ => by dsimp [ν']; split_ifs with h <;> [exact hν E h; exact le_rfl], ?_⟩
    have he : edgeMass ℋ ν' = edgeMass ℋ' ν := by
      simp only [edgeMass, ν']
      rw [← Finset.sum_filter]
      have hfilt : ℋ.filter (· ∈ ℋ') = ℋ' := by
        ext E; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hsub h
      rw [hfilt]
    have hdeg : ∀ L : Finset V, degNu ℋ ν' L = degNu ℋ' ν L := by
      intro L
      simp only [degNu, ν']
      rw [← Finset.sum_filter]
      have hfilt : (ℋ.filter (L ⊆ ·)).filter (· ∈ ℋ') = ℋ'.filter (L ⊆ ·) := by
        ext E
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨_, hL⟩, hE'⟩; exact ⟨hE', hL⟩
        · rintro ⟨hE', hL⟩; exact ⟨⟨hsub hE', hL⟩, hE'⟩
      rw [hfilt]
    have hlam_eq : lambdaP ℋ ν' p = lambdaP ℋ' ν p := by
      simp only [lambdaP]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [hdeg L]
    rw [hlam_eq, he]
    exact hlam

/-! ### 4. Pullback Measures (Appendix C.1) -/

/-- The pullback measure `ϑ ∘̂ π` on `ℋ` from a measure `ϑ` on `π(ℋ)`: each edge `E ∈ ℋ`
receives `ϑ(π(E)) / |{E' ∈ ℋ : π(E') = π(E)}|`. -/
noncomputable def pullbackMeasure [DecidableEq V] [DecidableEq U]
    (π : V → U) (ℋ : Finset (Finset V)) (ϑ : Finset U → ℝ) (E : Finset V) : ℝ :=
  ϑ (E.image π) / ((ℋ.filter (fun F => F.image π = E.image π)).card : ℝ)

lemma pullbackMeasure_nonneg [DecidableEq V] [DecidableEq U]
    (π : V → U) (ℋ : Finset (Finset V)) {ϑ : Finset U → ℝ}
    (hϑ : ∀ E' ∈ imageHypergraph π ℋ, 0 ≤ ϑ E') {E : Finset V} (hE : E ∈ ℋ) :
    0 ≤ pullbackMeasure π ℋ ϑ E := by
  unfold pullbackMeasure
  apply div_nonneg
  · exact hϑ (E.image π) (Finset.mem_image.mpr ⟨E, hE, rfl⟩)
  · exact Nat.cast_nonneg _

/-- Lemma C.1 (fiber sum): the pullback measure splits `ϑ(E')` uniformly across its fiber. -/
lemma pullbackMeasure_sum_fiber [DecidableEq V] [DecidableEq U]
    (π : V → U) (ℋ : Finset (Finset V)) (ϑ : Finset U → ℝ)
    {E' : Finset U} (hE' : E' ∈ imageHypergraph π ℋ) :
    ∑ E ∈ ℋ.filter (fun F => F.image π = E'), pullbackMeasure π ℋ ϑ E = ϑ E' := by
  have hne : (ℋ.filter (fun F => F.image π = E')).Nonempty := by
    rcases Finset.mem_image.mp hE' with ⟨E, hE, rfl⟩
    exact ⟨E, Finset.mem_filter.mpr ⟨hE, rfl⟩⟩
  have hcard_ne : ((ℋ.filter (fun F => F.image π = E')).card : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
  trans ∑ E ∈ ℋ.filter (fun F => F.image π = E'),
      ϑ E' / ((ℋ.filter (fun F => F.image π = E')).card : ℝ)
  · refine Finset.sum_congr rfl fun E hE => ?_
    have hEq := (Finset.mem_filter.mp hE).2
    simp [pullbackMeasure, hEq]
  · rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_ne]

/-- Edge mass is preserved by the pullback measure: `e(ϑ ∘̂ π) = e(ϑ)`. -/
lemma edgeMass_pullback [DecidableEq V] [DecidableEq U]
    (π : V → U) (ℋ : Finset (Finset V)) (ϑ : Finset U → ℝ) :
    edgeMass ℋ (pullbackMeasure π ℋ ϑ) = edgeMass (imageHypergraph π ℋ) ϑ := by
  unfold edgeMass imageHypergraph
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.image π)
    (fun E hE => Finset.mem_image.mpr ⟨E, hE, rfl⟩)]
  refine Finset.sum_congr rfl fun E' hE' => ?_
  exact pullbackMeasure_sum_fiber π ℋ ϑ hE'

/-- Uniformity-preserving pre-images `π←(L') = {L ⊆ V : π(L) = L' ∧ |L| = |L'|}`. -/
def unifPreimage [Fintype V] [DecidableEq V] [DecidableEq U]
    (π : V → U) (L' : Finset U) : Finset (Finset V) :=
  Finset.univ.filter fun L : Finset V => L.image π = L' ∧ L.card = L'.card

/-- Lemma C.1 (`stmt:degPullback`): if `|π(E)| = |E|` for every `E ∈ ℋ`, then for all `L'`,
`d_ϑ(L') = ∑_{L ∈ π←(L')} d_{ϑ ∘̂ π}(L)`. -/
lemma degNu_pullback [Fintype V] [DecidableEq V] [DecidableEq U]
    (π : V → U) (ℋ : Finset (Finset V)) (ϑ : Finset U → ℝ)
    (hpinj : ∀ E ∈ ℋ, (E.image π).card = E.card) (L' : Finset U) :
    degNu (imageHypergraph π ℋ) ϑ L' =
      ∑ L ∈ unifPreimage π L', degNu ℋ (pullbackMeasure π ℋ ϑ) L := by
  let μ := pullbackMeasure π ℋ ϑ
  have hlhs : degNu (imageHypergraph π ℋ) ϑ L' =
      ∑ E ∈ ℋ.filter (fun E => L' ⊆ E.image π), μ E := by
    unfold degNu
    have hstep1 : ∑ E' ∈ (imageHypergraph π ℋ).filter (L' ⊆ ·), ϑ E' =
        ∑ E' ∈ (imageHypergraph π ℋ).filter (L' ⊆ ·),
          ∑ E ∈ ℋ.filter (fun F => F.image π = E'), μ E := by
      refine Finset.sum_congr rfl fun E' hE' => ?_
      exact (pullbackMeasure_sum_fiber π ℋ ϑ (Finset.mem_filter.mp hE').1).symm
    rw [hstep1]
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.image π)
      (t := (imageHypergraph π ℋ).filter (L' ⊆ ·))]
    · refine Finset.sum_congr rfl fun E' hE' => ?_
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext E
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hE, _⟩, hEq⟩; exact ⟨hE, hEq⟩
      · rintro ⟨hE, hEq⟩
        exact ⟨⟨hE, hEq.symm ▸ (Finset.mem_filter.mp hE').2⟩, hEq⟩
    · intro E hE
      rcases Finset.mem_filter.mp hE with ⟨hEℋ, hL'⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨E, hEℋ, rfl⟩, hL'⟩
  rw [hlhs]
  trans ∑ L ∈ unifPreimage π L', ∑ E ∈ ℋ, if L ⊆ E then μ E else 0
  · symm
    rw [Finset.sum_comm]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun E hE => ?_
    by_cases hL' : L' ⊆ E.image π
    · rw [if_pos hL']
      have hinjE : Set.InjOn π (E : Set V) :=
        Finset.injOn_of_card_image_eq (hpinj E hE)
      let L₀ : Finset V := E.filter (fun v => π v ∈ L')
      have hL₀_sub : L₀ ⊆ E := Finset.filter_subset _ _
      have hL₀_img : L₀.image π = L' := by
        ext u
        simp only [Finset.mem_image, L₀, Finset.mem_filter]
        constructor
        · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
        · intro hu
          rcases Finset.mem_image.mp (hL' hu) with ⟨v, hvE, rfl⟩
          exact ⟨v, ⟨hvE, hu⟩, rfl⟩
      have hL₀_card : L₀.card = L'.card := by
        rw [← hL₀_img]
        exact (Finset.card_image_of_injOn (hinjE.mono (by exact_mod_cast hL₀_sub))).symm
      have hL₀_mem : L₀ ∈ unifPreimage π L' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL₀_img, hL₀_card⟩
      rw [Finset.sum_eq_single L₀]
      · simp [hL₀_sub]
      · intro L hL hne
        rw [if_neg]
        intro hLE
        apply hne
        have hL_img := (Finset.mem_filter.mp hL).2.1
        have hL_sub_L₀ : L ⊆ L₀ := by
          intro v hv
          refine Finset.mem_filter.mpr ⟨hLE hv, ?_⟩
          rw [← hL_img]
          exact Finset.mem_image_of_mem π hv
        exact Finset.eq_of_subset_of_card_le hL_sub_L₀ (by rw [hL₀_card, (Finset.mem_filter.mp hL).2.2])
      · intro hnot; exact absurd hL₀_mem hnot
    · rw [if_neg hL']
      have hzero : ∑ L ∈ unifPreimage π L', (if L ⊆ E then μ E else (0 : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun L hL => ?_
        rw [if_neg]
        intro hLE
        apply hL'
        rw [← (Finset.mem_filter.mp hL).2.1]
        exact Finset.image_subset_image hLE
      exact hzero
  · refine Finset.sum_congr rfl fun L _ => ?_
    simp [degNu, Finset.sum_filter, μ]

/-- Helper: sum of squares of nonnegative reals is at most the square of their sum. -/
lemma sum_sq_le_sq_sum {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    ∑ a ∈ s, (f a) ^ 2 ≤ (∑ a ∈ s, f a) ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_sq]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_cons_self _ _)
    have ht0 : 0 ≤ ∑ x ∈ t, f x :=
      Finset.sum_nonneg fun x hx => hf x (Finset.mem_cons_of_mem hx)
    have ih' := ih (fun x hx => hf x (Finset.mem_cons_of_mem hx))
    nlinarith

/-- Lemma C.2 (`stmt:lambdaPullback`): if `|π(E)| = |E|` for all `E ∈ ℋ`, then
`Λ_p(ϑ ∘̂ π) ≤ Λ_p(ϑ)`. -/
lemma lambdaP_pullback_le [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    (π : V → U) (ℋ : Finset (Finset V)) {ϑ : Finset U → ℝ}
    (hϑ : ∀ E' ∈ imageHypergraph π ℋ, 0 ≤ ϑ E')
    (hpinj : ∀ E ∈ ℋ, (E.image π).card = E.card) {p : ℝ} (hp : 0 < p) :
    lambdaP ℋ (pullbackMeasure π ℋ ϑ) p ≤ lambdaP (imageHypergraph π ℋ) ϑ p := by
  let μ := pullbackMeasure π ℋ ϑ
  have hμ_nn : ∀ E ∈ ℋ, 0 ≤ μ E := fun E hE => pullbackMeasure_nonneg π ℋ hϑ hE
  have h1 : ∑ L' ∈ Finset.univ.filter (fun L' : Finset U => 2 ≤ L'.card),
      ∑ L ∈ unifPreimage π L', (degNu ℋ μ L) ^ 2 * (p ^ L.card)⁻¹ ≤
      lambdaP (imageHypergraph π ℋ) ϑ p := by
    unfold lambdaP
    refine Finset.sum_le_sum fun L' _ => ?_
    rw [degNu_pullback π ℋ ϑ hpinj L']
    have hsq : ∑ L ∈ unifPreimage π L', (degNu ℋ μ L) ^ 2 ≤
        (∑ L ∈ unifPreimage π L', degNu ℋ μ L) ^ 2 :=
      sum_sq_le_sq_sum _ _ fun L _ => degNu_nonneg hμ_nn L
    trans (∑ L ∈ unifPreimage π L', (degNu ℋ μ L) ^ 2) * (p ^ L'.card)⁻¹
    · rw [Finset.sum_mul]
      refine le_of_eq (Finset.sum_congr rfl fun L hL => ?_)
      rw [(Finset.mem_filter.mp hL).2.2]
    · exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr (pow_nonneg hp.le _))
  have h2 : lambdaP ℋ μ p ≤
      ∑ L' ∈ Finset.univ.filter (fun L' : Finset U => 2 ≤ L'.card),
        ∑ L ∈ unifPreimage π L', (degNu ℋ μ L) ^ 2 * (p ^ L.card)⁻¹ := by
    let good : Finset (Finset V) :=
      Finset.univ.filter fun L : Finset V => 2 ≤ L.card ∧ (L.image π).card = L.card
    have hgood_eq : ∑ L ∈ good, (degNu ℋ μ L) ^ 2 * (p ^ L.card)⁻¹ =
        ∑ L' ∈ Finset.univ.filter (fun L' : Finset U => 2 ≤ L'.card),
          ∑ L ∈ unifPreimage π L', (degNu ℋ μ L) ^ 2 * (p ^ L.card)⁻¹ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.image π)
        (t := Finset.univ.filter (fun L' : Finset U => 2 ≤ L'.card))]
      · refine Finset.sum_congr rfl fun L' hL' => ?_
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext L
        simp only [Finset.mem_filter, good, unifPreimage, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, hcard⟩, rfl⟩; exact ⟨rfl, hcard.symm⟩
        · rintro ⟨rfl, hcard⟩
          exact ⟨⟨by rw [hcard]; exact (Finset.mem_filter.mp hL').2, hcard.symm⟩, rfl⟩
      · intro L hL
        rcases (Finset.mem_filter.mp hL).2 with ⟨h2L, hcard⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcard]; exact h2L⟩
    rw [← hgood_eq]
    unfold lambdaP
    rw [Finset.sum_subset (s₁ := good) (s₂ := Finset.univ.filter (fun L : Finset V => 2 ≤ L.card))]
    · intro L hL
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hL).2.1⟩
    · intro L hL hnot
      have h2L : 2 ≤ L.card := (Finset.mem_filter.mp hL).2
      have hne_card : (L.image π).card ≠ L.card := by
        intro hEq
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2L, hEq⟩)
      have hdeg0 : degNu ℋ μ L = 0 := by
        unfold degNu
        refine Finset.sum_eq_zero fun E hE => ?_
        exfalso
        rcases Finset.mem_filter.mp hE with ⟨hEℋ, hLE⟩
        have hinjE : Set.InjOn π (E : Set V) :=
          Finset.injOn_of_card_image_eq (hpinj E hEℋ)
        have hEq := Finset.card_image_of_injOn (hinjE.mono (by exact_mod_cast hLE))
        exact hne_card hEq
      simp [hdeg0]
  exact le_trans h2 h1

/-- Corollary (`stmt:wholeCopiesAreJanson` / `stmt:pullbackPreservesLambdaProperties`):
if `|π(E)| = |E|` for all `E ∈ ℋ` and `π(ℋ)` is `(p, R)`-Janson, then `ℋ` is `(p, R)`-Janson. -/
theorem isJanson_of_image [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    (π : V → U) (ℋ : Finset (Finset V)) {p R : ℝ} (hp : 0 < p)
    (hpinj : ∀ E ∈ ℋ, (E.image π).card = E.card)
    (hJ : IsJanson (imageHypergraph π ℋ) p R) : IsJanson ℋ p R := by
  rcases hJ with hle | ⟨ϑ, hϑ, hlam⟩
  · exact Or.inl hle
  · right
    refine ⟨pullbackMeasure π ℋ ϑ, fun E hE => pullbackMeasure_nonneg π ℋ hϑ hE, ?_⟩
    rw [edgeMass_pullback]
    exact lt_of_le_of_lt (lambdaP_pullback_le π ℋ hϑ hpinj hp) hlam

/-! ### 5. Bounded Squared-Degree Janson Witness (Appendix C.2, `stmt:boundDegreeSquared`) -/

/-- Convex combination of two `(p, R)`-Janson witnesses with equal mass `y` is still a
`(p, R)`-Janson witness with mass `y`. -/
lemma lambdaP_convex_lt [Fintype V] [DecidableEq V] {ℋ : Finset (Finset V)}
    {μ μ' : Finset V → ℝ} {p R y τ : ℝ} (hp : 0 < p) (hR : 0 < R)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hlam1 : lambdaP ℋ μ p < y ^ 2 / R) (hlam2 : lambdaP ℋ μ' p < y ^ 2 / R) :
    lambdaP ℋ (fun E => (1 - τ) * μ E + τ * μ' E) p < y ^ 2 / R := by
  let S := Finset.univ.filter (fun L : Finset V => 2 ≤ L.card)
  let a : Finset V → ℝ := fun L => degNu ℋ μ L * Real.sqrt (p ^ L.card)⁻¹
  let b : Finset V → ℝ := fun L => degNu ℋ μ' L * Real.sqrt (p ^ L.card)⁻¹
  have ha_sq : ∑ L ∈ S, (a L) ^ 2 = lambdaP ℋ μ p := by
    unfold lambdaP
    refine Finset.sum_congr rfl fun L _ => ?_
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (pow_nonneg hp.le _))]
  have hb_sq : ∑ L ∈ S, (b L) ^ 2 = lambdaP ℋ μ' p := by
    unfold lambdaP
    refine Finset.sum_congr rfl fun L _ => ?_
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (pow_nonneg hp.le _))]
  have hcomb : lambdaP ℋ (fun E => (1 - τ) * μ E + τ * μ' E) p =
      (1 - τ) ^ 2 * lambdaP ℋ μ p + 2 * τ * (1 - τ) * (∑ L ∈ S, a L * b L) +
      τ ^ 2 * lambdaP ℋ μ' p := by
    rw [← ha_sq, ← hb_sq]
    unfold lambdaP
    simp only [degNu_add, degNu_smul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun L _ => ?_
    dsimp [a, b]
    have hsq := Real.sq_sqrt (inv_nonneg.mpr (pow_nonneg hp.le L.card))
    have hmul_sq : Real.sqrt (p ^ L.card)⁻¹ * Real.sqrt (p ^ L.card)⁻¹ = (p ^ L.card)⁻¹ := by
      rw [← sq, hsq]
    calc
      ((1 - τ) * degNu ℋ μ L + τ * degNu ℋ μ' L) ^ 2 * (p ^ L.card)⁻¹
          = (1 - τ) ^ 2 * ((degNu ℋ μ L) ^ 2 * (p ^ L.card)⁻¹) +
            2 * τ * (1 - τ) * (degNu ℋ μ L * degNu ℋ μ' L * (p ^ L.card)⁻¹) +
            τ ^ 2 * ((degNu ℋ μ' L) ^ 2 * (p ^ L.card)⁻¹) := by ring
      _ = (1 - τ) ^ 2 * (degNu ℋ μ L * Real.sqrt (p ^ L.card)⁻¹) ^ 2 +
          2 * τ * (1 - τ) * (degNu ℋ μ L * Real.sqrt (p ^ L.card)⁻¹ *
            (degNu ℋ μ' L * Real.sqrt (p ^ L.card)⁻¹)) +
          τ ^ 2 * (degNu ℋ μ' L * Real.sqrt (p ^ L.card)⁻¹) ^ 2 := by
        rw [mul_pow, mul_pow, hsq]
        have hmid : degNu ℋ μ L * Real.sqrt (p ^ L.card)⁻¹ *
            (degNu ℋ μ' L * Real.sqrt (p ^ L.card)⁻¹) =
            degNu ℋ μ L * degNu ℋ μ' L * (p ^ L.card)⁻¹ := by
          calc
            degNu ℋ μ L * Real.sqrt (p ^ L.card)⁻¹ *
                (degNu ℋ μ' L * Real.sqrt (p ^ L.card)⁻¹)
                = degNu ℋ μ L * degNu ℋ μ' L *
                    (Real.sqrt (p ^ L.card)⁻¹ * Real.sqrt (p ^ L.card)⁻¹) := by ring
            _ = degNu ℋ μ L * degNu ℋ μ' L * (p ^ L.card)⁻¹ := by rw [hmul_sq]
        rw [hmid]
  rw [hcomb]
  have hcs : (∑ L ∈ S, a L * b L) ^ 2 ≤ (∑ L ∈ S, (a L) ^ 2) * (∑ L ∈ S, (b L) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq S a b
  rw [ha_sq, hb_sq] at hcs
  have hcross : ∑ L ∈ S, a L * b L ≤ Real.sqrt (lambdaP ℋ μ p * lambdaP ℋ μ' p) := by
    by_cases hpos : 0 ≤ ∑ L ∈ S, a L * b L
    · rw [← Real.sqrt_sq hpos]
      exact Real.sqrt_le_sqrt hcs
    · exact le_trans (le_of_not_ge hpos) (Real.sqrt_nonneg _)
  have h1m : 0 ≤ 1 - τ := sub_nonneg.mpr hτ1
  have hsqrt_mul : Real.sqrt (lambdaP ℋ μ p * lambdaP ℋ μ' p) =
      Real.sqrt (lambdaP ℋ μ p) * Real.sqrt (lambdaP ℋ μ' p) :=
    Real.sqrt_mul (lambdaP_nonneg hp.le) _
  have hupper : (1 - τ) ^ 2 * lambdaP ℋ μ p + 2 * τ * (1 - τ) * (∑ L ∈ S, a L * b L) +
      τ ^ 2 * lambdaP ℋ μ' p ≤
      ((1 - τ) * Real.sqrt (lambdaP ℋ μ p) + τ * Real.sqrt (lambdaP ℋ μ' p)) ^ 2 := by
    have h1sq := Real.sq_sqrt (lambdaP_nonneg (ℋ := ℋ) (ν := μ) hp.le)
    have h2sq := Real.sq_sqrt (lambdaP_nonneg (ℋ := ℋ) (ν := μ') hp.le)
    have h2t : 0 ≤ 2 * τ * (1 - τ) := by positivity
    have := mul_le_mul_of_nonneg_left hcross h2t
    rw [hsqrt_mul] at this
    nlinarith [h1sq, h2sq]
  have hs1 : Real.sqrt (lambdaP ℋ μ p) < Real.sqrt (y ^ 2 / R) :=
    Real.sqrt_lt_sqrt (lambdaP_nonneg hp.le) hlam1
  have hs2 : Real.sqrt (lambdaP ℋ μ' p) < Real.sqrt (y ^ 2 / R) :=
    Real.sqrt_lt_sqrt (lambdaP_nonneg hp.le) hlam2
  have hlin : (1 - τ) * Real.sqrt (lambdaP ℋ μ p) + τ * Real.sqrt (lambdaP ℋ μ' p) <
      Real.sqrt (y ^ 2 / R) := by
    by_cases hτ0' : τ = 0
    · subst hτ0'; simpa using hs1
    · have hτpos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτ0')
      have h1 : (1 - τ) * Real.sqrt (lambdaP ℋ μ p) ≤ (1 - τ) * Real.sqrt (y ^ 2 / R) :=
        mul_le_mul_of_nonneg_left hs1.le h1m
      have h2 : τ * Real.sqrt (lambdaP ℋ μ' p) < τ * Real.sqrt (y ^ 2 / R) :=
        mul_lt_mul_of_pos_left hs2 hτpos
      linarith
  have hnn_lin : 0 ≤ (1 - τ) * Real.sqrt (lambdaP ℋ μ p) + τ * Real.sqrt (lambdaP ℋ μ' p) := by
    positivity
  have hsq_lt : ((1 - τ) * Real.sqrt (lambdaP ℋ μ p) + τ * Real.sqrt (lambdaP ℋ μ' p)) ^ 2 <
      (Real.sqrt (y ^ 2 / R)) ^ 2 :=
    sq_lt_sq' (by linarith [Real.sqrt_nonneg (y ^ 2 / R)]) hlin
  rw [Real.sq_sqrt (div_nonneg (sq_nonneg y) hR.le)] at hsq_lt
  exact lt_of_le_of_lt hupper hsq_lt

/-- Appendix C.2 (`stmt:boundDegreeSquared`): If `ℋ` is an `s`-uniform hypergraph on `V` such that
every `W ⊆ V` with `|W| ≥ (1 - β)|V|` induces a `(p, R)`-Janson subhypergraph, then there exists a
witness `μ` on `ℋ` with `e(μ) = √R`, `Λ_p(μ) < e(μ)^2 / R`, and
`∑_{v ∈ V} d_μ(v)^2 ≤ 2 s^2 e(μ)^2 / (β |V|)`.

Uses an infimum / almost-minimizer argument (avoiding compactness on an open constraint set). -/
theorem exists_janson_bounded_degSq [Fintype V] [DecidableEq V]
    {ℋ : Finset (Finset V)} {s : ℕ} {p R β : ℝ}
    (hunif : IsUniform ℋ s) (hp : 0 < p) (hR : 0 < R)
    (hβ0 : 0 < β) (hV : 0 < Fintype.card V)
    (hsubJ : ∀ W : Finset V, (1 - β) * (Fintype.card V : ℝ) ≤ (W.card : ℝ) →
      IsJanson (inducedHypergraph ℋ W) p R) :
    ∃ μ : Finset V → ℝ,
      (∀ E ∈ ℋ, 0 ≤ μ E) ∧
      edgeMass ℋ μ = Real.sqrt R ∧
      lambdaP ℋ μ p < (edgeMass ℋ μ) ^ 2 / R ∧
      ∑ v : V, (degNu ℋ μ {v}) ^ 2 ≤
        2 * (s : ℝ) ^ 2 * (edgeMass ℋ μ) ^ 2 / (β * (Fintype.card V : ℝ)) := by
  let y := Real.sqrt R
  have hy_pos : 0 < y := Real.sqrt_pos.mpr hR
  let valid : Set (Finset V → ℝ) :=
    {μ | (∀ E ∈ ℋ, 0 ≤ μ E) ∧ edgeMass ℋ μ = y ∧ lambdaP ℋ μ p < y ^ 2 / R}
  let vals : Set ℝ := (fun μ => ∑ v : V, (degNu ℋ μ {v}) ^ 2) '' valid
  have hvalid_ne : valid.Nonempty := by
    have hfull : IsJanson (inducedHypergraph ℋ Finset.univ) p R := by
      apply hsubJ Finset.univ
      rw [Finset.card_univ]
      nlinarith [show (0 : ℝ) < Fintype.card V from Nat.cast_pos.mpr hV]
    have hind_eq : inducedHypergraph ℋ Finset.univ = ℋ := by
      ext E; simp [inducedHypergraph]
    rw [hind_eq] at hfull
    obtain ⟨μ, hμ, he, hlam⟩ := isJanson_normalised hp hR hy_pos hfull
    exact ⟨μ, hμ, he, hlam⟩
  have hvals_ne : vals.Nonempty := hvalid_ne.image _
  have hvals_bdd : BddBelow vals := ⟨0, by
    rintro _ ⟨μ, _, rfl⟩
    exact Finset.sum_nonneg fun v _ => sq_nonneg _⟩
  let m := sInf vals
  let B := 2 * (s : ℝ) ^ 2 * y ^ 2 / (β * (Fintype.card V : ℝ))
  -- If m < B we immediately pick μ with sum ≤ B; in fact we show m ≤ B, and even simpler:
  -- suppose by contradiction every μ ∈ valid has sum > B. Then m ≥ B.
  by_contra hnone
  push Not at hnone
  have hm_ge : B ≤ m := by
    refine le_csInf hvals_ne ?_
    rintro _ ⟨μ, ⟨hμ, he, hlam⟩, rfl⟩
    have hlt := hnone μ hμ he (by rw [he]; exact hlam)
    rw [he] at hlt
    exact hlt.le
  have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hV
  -- Note s > 0, else all degNu = 0 and sum = 0 ≤ B
  have hs_pos : 0 < s := by
    rcases hvalid_ne with ⟨μ, hμ, he, hlam⟩
    by_contra hs0
    have hs_eq : s = 0 := by omega
    have hsum0 : ∑ v : V, (degNu ℋ μ {v}) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      have hdeg0 : degNu ℋ μ {v} = 0 := by
        unfold degNu
        refine Finset.sum_eq_zero fun E hE => ?_
        exfalso
        rcases Finset.mem_filter.mp hE with ⟨hEℋ, hvE⟩
        have hcard0 := hunif E hEℋ
        rw [hs_eq, Finset.card_eq_zero] at hcard0
        subst hcard0
        exact Finset.notMem_empty v (Finset.singleton_subset_iff.mp hvE)
      simp [hdeg0]
    have hlt := hnone μ hμ he (by rw [he]; exact hlam)
    rw [hsum0, he] at hlt
    have hB0 : 0 ≤ B := by positivity
    linarith
  have hB_pos : 0 < B := by
    have : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
    positivity
  have hm_pos : 0 < m := lt_of_lt_of_le hB_pos hm_ge
  -- Choose τ = min (1/2) (1 / (2 * β * |V|)) so 1 - τ + β * |V| * τ^2 ≤ 1 - τ / 2 < 1
  let τ : ℝ := min (1 / 2) (1 / (2 * β * (Fintype.card V : ℝ)))
  have hτ_pos : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ_le_half : τ ≤ 1 / 2 := min_le_left _ _
  have hτ_le_inv : τ ≤ 1 / (2 * β * (Fintype.card V : ℝ)) := min_le_right _ _
  have hτ_le_one : τ ≤ 1 := by linarith
  have hfactor : 1 - τ + β * (Fintype.card V : ℝ) * τ ^ 2 ≤ 1 - τ / 2 := by
    have h1 : β * (Fintype.card V : ℝ) * τ ≤ 1 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hτ_le_inv (show 0 ≤ β * (Fintype.card V : ℝ) by positivity)
      have hsimp : β * (Fintype.card V : ℝ) * (1 / (2 * β * (Fintype.card V : ℝ))) = 1 / 2 := by
        field_simp
      linarith
    nlinarith
  have hfac_lt : 1 - τ / 2 < 1 := by linarith
  have hfac_pos : 0 < 1 - τ / 2 := by linarith
  -- Pick μ ∈ valid with sum < m / (1 - τ / 2) (since m < m / (1 - τ / 2))
  have hm_lt : m < m / (1 - τ / 2) := by
    rw [lt_div_iff₀ hfac_pos]
    nlinarith
  obtain ⟨val, ⟨μ, hμ_val, rfl⟩, hval_lt⟩ := (csInf_lt_iff hvals_bdd hvals_ne).mp hm_lt
  rcases hμ_val with ⟨hμ_nn, hμ_mass, hμ_lam⟩
  have hsum_gt_B : B < ∑ v : V, (degNu ℋ μ {v}) ^ 2 := by
    have := hnone μ hμ_nn hμ_mass (by rw [hμ_mass]; exact hμ_lam)
    rw [hμ_mass] at this
    exact this
  -- Define W = {v : d_μ(v) ≤ s * y / (β * |V|)}
  let thresh := (s : ℝ) * y / (β * (Fintype.card V : ℝ))
  let W : Finset V := Finset.univ.filter fun v => degNu ℋ μ {v} ≤ thresh
  have hW_card : (1 - β) * (Fintype.card V : ℝ) ≤ (W.card : ℝ) := by
    let Wc := Finset.univ.filter fun v => thresh < degNu ℋ μ {v}
    have hpart : W.card + Wc.card = Fintype.card V := by
      have hunion : W ∪ Wc = Finset.univ := by
        ext v; simp only [W, Wc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact le_or_gt (degNu ℋ μ {v}) thresh
      have hdisj : Disjoint W Wc := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact not_lt_of_ge (Finset.mem_filter.mp hv1).2 (Finset.mem_filter.mp hv2).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hmarkov : (Wc.card : ℝ) * thresh ≤ (s : ℝ) * y := by
      calc
        (Wc.card : ℝ) * thresh = ∑ _v ∈ Wc, thresh := by simp [nsmul_eq_mul]
        _ ≤ ∑ v ∈ Wc, degNu ℋ μ {v} :=
          Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2.le
        _ ≤ ∑ v : V, degNu ℋ μ {v} :=
          Finset.sum_le_univ_sum_of_nonneg fun v => degNu_nonneg hμ_nn {v}
        _ = (s : ℝ) * y := by rw [sum_degNu_singletons hunif μ, hμ_mass]
    have hthresh_pos : 0 < thresh := by
      have : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
      positivity
    have hWc_le : (Wc.card : ℝ) ≤ β * (Fintype.card V : ℝ) := by
      rw [← mul_le_mul_iff_left₀ hthresh_pos]
      have hEq : β * (Fintype.card V : ℝ) * thresh = (s : ℝ) * y := by
        dsimp [thresh]; field_simp
      linarith
    have hpartR : (W.card : ℝ) + (Wc.card : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hpart
    linarith
  -- Obtain μ' supported on ℋ[W]
  obtain ⟨μ'_raw, hμ'_nn, hμ'_mass, hμ'_lam⟩ := isJanson_normalised hp hR hy_pos (hsubJ W hW_card)
  let μ' : Finset V → ℝ := fun E => if E ∈ inducedHypergraph ℋ W then μ'_raw E else 0
  have hμ'_nn_full : ∀ E ∈ ℋ, 0 ≤ μ' E := fun E _ => by
    dsimp [μ']; split_ifs with h <;> [exact hμ'_nn E h; exact le_rfl]
  have hμ'_mass_full : edgeMass ℋ μ' = y := by
    have : edgeMass ℋ μ' = edgeMass (inducedHypergraph ℋ W) μ'_raw := by
      simp only [edgeMass, μ']
      rw [← Finset.sum_filter]
      have hfilt : ℋ.filter (· ∈ inducedHypergraph ℋ W) = inducedHypergraph ℋ W := by
        ext E; simp [inducedHypergraph]
      rw [hfilt]
    rw [this, hμ'_mass]
  have hμ'_deg_eq : ∀ L : Finset V, degNu ℋ μ' L = degNu (inducedHypergraph ℋ W) μ'_raw L := by
    intro L
    simp only [degNu, μ']
    rw [← Finset.sum_filter]
    have hfilt : (ℋ.filter (L ⊆ ·)).filter (· ∈ inducedHypergraph ℋ W) =
        (inducedHypergraph ℋ W).filter (L ⊆ ·) := by
      ext E; simp only [Finset.mem_filter, inducedHypergraph]; tauto
    rw [hfilt]
  have hμ'_lam_full : lambdaP ℋ μ' p < y ^ 2 / R := by
    have : lambdaP ℋ μ' p = lambdaP (inducedHypergraph ℋ W) μ'_raw p := by
      simp only [lambdaP]
      refine Finset.sum_congr rfl fun L _ => by rw [hμ'_deg_eq L]
    rw [this]
    exact hμ'_lam
  have hμ'_zero_out : ∀ v : V, v ∉ W → degNu ℋ μ' {v} = 0 := by
    intro v hv
    rw [hμ'_deg_eq]
    unfold degNu
    refine Finset.sum_eq_zero fun E hE => ?_
    exfalso
    rcases Finset.mem_filter.mp hE with ⟨hEW, hvE⟩
    exact hv ((Finset.mem_filter.mp hEW).2 (Finset.singleton_subset_iff.mp hvE))
  -- Convex combination μ'' = (1 - τ) μ + τ μ'
  let μ'' : Finset V → ℝ := fun E => (1 - τ) * μ E + τ * μ' E
  have hμ''_val : μ'' ∈ valid := by
    refine ⟨fun E hE => by
        dsimp [μ'']
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr hτ_le_one) (hμ_nn E hE))
          (mul_nonneg hτ_pos.le (hμ'_nn_full E hE)),
      ?_, lambdaP_convex_lt hp hR hτ_pos.le hτ_le_one hμ_lam hμ'_lam_full⟩
    rw [edgeMass_add, edgeMass_smul, edgeMass_smul, hμ_mass, hμ'_mass_full]
    ring
  -- Bound ∑ d_{μ''}(v)^2 < m
  have hcross_bound : ∑ v : V, degNu ℋ μ {v} * degNu ℋ μ' {v} ≤
      (1 / 2) * ∑ v : V, (degNu ℋ μ {v}) ^ 2 := by
    have hsum_W : ∑ v : V, degNu ℋ μ {v} * degNu ℋ μ' {v} =
        ∑ v ∈ W, degNu ℋ μ {v} * degNu ℋ μ' {v} := by
      symm
      refine Finset.sum_subset (Finset.subset_univ W) fun v _ hv => ?_
      rw [hμ'_zero_out v hv, mul_zero]
    rw [hsum_W]
    calc
      ∑ v ∈ W, degNu ℋ μ {v} * degNu ℋ μ' {v}
          ≤ ∑ v ∈ W, thresh * degNu ℋ μ' {v} :=
            Finset.sum_le_sum fun v hv =>
              mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hv).2 (degNu_nonneg hμ'_nn_full {v})
      _ = thresh * ∑ v ∈ W, degNu ℋ μ' {v} := by rw [Finset.mul_sum]
      _ ≤ thresh * ∑ v : V, degNu ℋ μ' {v} :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun v => degNu_nonneg hμ'_nn_full {v})
              (by positivity)
      _ = thresh * ((s : ℝ) * y) := by rw [sum_degNu_singletons hunif μ', hμ'_mass_full]
      _ = (1 / 2) * B := by dsimp [thresh, B]; ring
      _ ≤ (1 / 2) * ∑ v : V, (degNu ℋ μ {v}) ^ 2 := by linarith
  have hthird_bound : ∑ v : V, (degNu ℋ μ' {v}) ^ 2 ≤
      β * (Fintype.card V : ℝ) * ∑ v : V, (degNu ℋ μ {v}) ^ 2 := by
    have hsq_le : ∑ v : V, (degNu ℋ μ' {v}) ^ 2 ≤ (∑ v : V, degNu ℋ μ' {v}) ^ 2 :=
      sum_sq_le_sq_sum Finset.univ (fun v => degNu ℋ μ' {v}) fun v _ => degNu_nonneg hμ'_nn_full {v}
    have hsy : (∑ v : V, degNu ℋ μ' {v}) ^ 2 = (s : ℝ) ^ 2 * y ^ 2 := by
      rw [sum_degNu_singletons hunif μ', hμ'_mass_full]; ring
    have hB_eq : (s : ℝ) ^ 2 * y ^ 2 = (1 / 2) * (β * (Fintype.card V : ℝ)) * B := by
      dsimp [B]; field_simp
    have hβV_pos : 0 < β * (Fintype.card V : ℝ) := by positivity
    nlinarith
  have hexpand : ∑ v : V, (degNu ℋ μ'' {v}) ^ 2 =
      (1 - τ) ^ 2 * ∑ v : V, (degNu ℋ μ {v}) ^ 2 +
      2 * τ * (1 - τ) * ∑ v : V, degNu ℋ μ {v} * degNu ℋ μ' {v} +
      τ ^ 2 * ∑ v : V, (degNu ℋ μ' {v}) ^ 2 := by
    simp only [μ'', degNu_add, degNu_smul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  have hμ''_sum_lt : ∑ v : V, (degNu ℋ μ'' {v}) ^ 2 < m := by
    have hS_nn : 0 ≤ ∑ v : V, (degNu ℋ μ {v}) ^ 2 :=
      Finset.sum_nonneg fun v _ => sq_nonneg _
    have h1 : ∑ v : V, (degNu ℋ μ'' {v}) ^ 2 ≤
        (1 - τ + β * (Fintype.card V : ℝ) * τ ^ 2) * ∑ v : V, (degNu ℋ μ {v}) ^ 2 := by
      rw [hexpand]
      have h2t : 0 ≤ 2 * τ * (1 - τ) := by positivity
      have hc1 := mul_le_mul_of_nonneg_left hcross_bound h2t
      have hc2 := mul_le_mul_of_nonneg_left hthird_bound (sq_nonneg τ)
      nlinarith
    have h2 : (1 - τ + β * (Fintype.card V : ℝ) * τ ^ 2) * ∑ v : V, (degNu ℋ μ {v}) ^ 2 ≤
        (1 - τ / 2) * ∑ v : V, (degNu ℋ μ {v}) ^ 2 :=
      mul_le_mul_of_nonneg_right hfactor hS_nn
    have h3 : (1 - τ / 2) * ∑ v : V, (degNu ℋ μ {v}) ^ 2 < m := by
      have := mul_lt_mul_of_pos_left hval_lt hfac_pos
      rwa [mul_div_cancel₀ _ hfac_pos.ne'] at this
    linarith
  have hm_le_μ'' : m ≤ ∑ v : V, (degNu ℋ μ'' {v}) ^ 2 :=
    csInf_le hvals_bdd ⟨μ'', hμ''_val, rfl⟩
  linarith

end InducedRamsey
