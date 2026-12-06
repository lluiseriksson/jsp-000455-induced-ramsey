import InducedRamsey.Defs
import InducedRamsey.ContainersCover
import InducedRamsey.ContainersHardcore

/-!
# Container Theorem for Non-Janson Sets (Section 7, `stmt:containersForNonJanson`)

This file formalizes Theorem `stmt:containersForNonJanson` of
Aragão–Campos–Dahia–Filipe–Marciano (`arXiv:2509.22629`), combining:
- `containers_hardcore` (Appendix A),
- `containers_non_janson_of_cover` (Campos–Samotij Theorem A + Appendix B),
- `exists_janson_bounded_degSq` and pullback measures (Appendix C).

The extra vertex `v ∉ U` is modeled cleanly by `Option U` (`none` = `v`, `some u` = `u ∈ U`).
-/

open scoped BigOperators
open Finset

namespace InducedRamsey

variable {V U : Type*}

/-! ### 1. Option-Lifted Hypergraphs (`U ∪ {v}` modeled as `Option U`) -/

/-- Lift a hypergraph `ℱ` on `U` into `Option U` via `Option.some`. -/
def liftOpt [DecidableEq U] (ℱ : Finset (Finset U)) : Finset (Finset (Option U)) :=
  ℱ.image (Finset.image Option.some)

/-- Edge-wise inclusion `π_v(𝒢) = {π(E) ∪ {v} : E ∈ 𝒢}` inside `Option U` (`none` = `v`). -/
def piV [DecidableEq U] (π : V → U) (𝒢 : Finset (Finset V)) : Finset (Finset (Option U)) :=
  𝒢.image fun E => insert none ((E.image π).image Option.some)

/-- Projection `L ↦ L \ {v}` from `Finset (Option U)` to `Finset U`. -/
def projOpt [Fintype U] [DecidableEq U] (L : Finset (Option U)) : Finset U :=
  Finset.univ.filter fun u : U => some u ∈ L

/-- Extension of a measure `μ` on `π(ℋ')` to `π_v(ℋ')`: `barMeasure μ (E ∪ {v}) = μ(E)`. -/
def barMeasure [Fintype U] [DecidableEq U] (μ : Finset U → ℝ) (E : Finset (Option U)) : ℝ :=
  if none ∈ E then μ (projOpt E) else 0

/-- Lifting of a measure `ρ` on `ℱ` to `liftOpt ℱ`: `rhoMeasure ρ (E.image some) = ρ(E)`. -/
def rhoMeasure [Fintype U] [DecidableEq U] (ρ : Finset U → ℝ) (E : Finset (Option U)) : ℝ :=
  if none ∉ E then ρ (projOpt E) else 0

lemma projOpt_image_some [Fintype U] [DecidableEq U] (E : Finset U) :
    projOpt (E.image Option.some) = E := by
  ext u
  simp [projOpt]

lemma projOpt_insert_none [Fintype U] [DecidableEq U] (E : Finset U) :
    projOpt (insert none (E.image Option.some)) = E := by
  ext u
  simp [projOpt]

lemma disjoint_piV_liftOpt [DecidableEq U] (π : V → U) (𝒢 : Finset (Finset V))
    (ℱ : Finset (Finset U)) :
    Disjoint (piV π 𝒢) (liftOpt ℱ) := by
  rw [Finset.disjoint_left]
  intro E hE1 hE2
  rcases Finset.mem_image.mp hE1 with ⟨G, _, rfl⟩
  rcases Finset.mem_image.mp hE2 with ⟨F, _, hEq⟩
  have hmem : (none : Option U) ∈ F.image Option.some := hEq ▸ Finset.mem_insert_self none _
  rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
  exact Option.some_ne_none u hu

lemma piV_mono [DecidableEq U] (π : V → U) {𝒢₁ 𝒢₂ : Finset (Finset V)} (h : 𝒢₁ ⊆ 𝒢₂) :
    piV π 𝒢₁ ⊆ piV π 𝒢₂ :=
  Finset.image_subset_image h

lemma piV_eq_image_image [DecidableEq U] (π : V → U) (𝒢 : Finset (Finset V)) :
    piV π 𝒢 = (imageHypergraph π 𝒢).image (fun E : Finset U => insert none (E.image Option.some)) := by
  unfold piV imageHypergraph
  rw [Finset.image_image]
  rfl

lemma insert_none_image_some_injective [DecidableEq U] :
    Function.Injective (fun E : Finset U => insert (none : Option U) (E.image Option.some)) := by
  intro E₁ E₂ hEq
  ext u
  have hmem := Finset.ext_iff.mp hEq (some u)
  simpa using hmem

lemma image_some_injective [DecidableEq U] :
    Function.Injective (fun E : Finset U => E.image (Option.some : U → Option U)) := by
  intro E₁ E₂ hEq
  ext u
  have hmem := Finset.ext_iff.mp hEq (some u)
  simpa using hmem

lemma edgeMass_piV_barMeasure [Fintype U] [DecidableEq U]
    (π : V → U) (𝒢 : Finset (Finset V)) (μ : Finset U → ℝ) :
    edgeMass (piV π 𝒢) (barMeasure μ) = edgeMass (imageHypergraph π 𝒢) μ := by
  unfold edgeMass
  rw [piV_eq_image_image, Finset.sum_image (fun _ _ _ _ h => insert_none_image_some_injective h)]
  refine Finset.sum_congr rfl fun E _ => ?_
  simp [barMeasure, projOpt_insert_none]

lemma edgeMass_liftOpt_rhoMeasure [Fintype U] [DecidableEq U]
    (ℱ : Finset (Finset U)) (ρ : Finset U → ℝ) :
    edgeMass (liftOpt ℱ) (rhoMeasure ρ) = edgeMass ℱ ρ := by
  unfold edgeMass liftOpt
  rw [Finset.sum_image (fun _ _ _ _ h => image_some_injective h)]
  refine Finset.sum_congr rfl fun E _ => ?_
  have hnot : (none : Option U) ∉ E.image Option.some := by simp
  simp [rhoMeasure, hnot, projOpt_image_some]

lemma edgeMass_union_combined [Fintype U] [DecidableEq U]
    (π : V → U) (𝒢 : Finset (Finset V)) (ℱ : Finset (Finset U))
    (ρ μ : Finset U → ℝ) :
    edgeMass (piV π 𝒢 ∪ liftOpt ℱ) (fun E => rhoMeasure ρ E + barMeasure μ E) =
      edgeMass ℱ ρ + edgeMass (imageHypergraph π 𝒢) μ := by
  unfold edgeMass
  rw [Finset.sum_union (disjoint_piV_liftOpt π 𝒢 ℱ)]
  have h1 : ∑ E ∈ piV π 𝒢, (rhoMeasure ρ E + barMeasure μ E) =
      edgeMass (imageHypergraph π 𝒢) μ := by
    rw [← edgeMass_piV_barMeasure π 𝒢 μ]
    unfold edgeMass
    refine Finset.sum_congr rfl fun E hE => ?_
    rcases Finset.mem_image.mp hE with ⟨G, _, rfl⟩
    simp [rhoMeasure]
  have h2 : ∑ E ∈ liftOpt ℱ, (rhoMeasure ρ E + barMeasure μ E) = edgeMass ℱ ρ := by
    rw [← edgeMass_liftOpt_rhoMeasure ℱ ρ]
    unfold edgeMass
    refine Finset.sum_congr rfl fun E hE => ?_
    rcases Finset.mem_image.mp hE with ⟨F, _, rfl⟩
    have hnot : (none : Option U) ∉ F.image Option.some := by simp
    simp [barMeasure, hnot]
  rw [h1, h2, add_comm]
  rfl

lemma degNu_piV_barMeasure [Fintype U] [DecidableEq U]
    (π : V → U) (𝒢 : Finset (Finset V)) (μ : Finset U → ℝ) (L : Finset (Option U)) :
    degNu (piV π 𝒢) (barMeasure μ) L = degNu (imageHypergraph π 𝒢) μ (projOpt L) := by
  unfold degNu
  rw [piV_eq_image_image]
  have hfilt : ((imageHypergraph π 𝒢).image (fun E => insert none (E.image Option.some))).filter (L ⊆ ·) =
      ((imageHypergraph π 𝒢).filter (projOpt L ⊆ ·)).image (fun E => insert none (E.image Option.some)) := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨E, hE, rfl⟩, hL⟩
      refine ⟨E, ⟨hE, ?_⟩, rfl⟩
      intro u hu
      have hsu : some u ∈ insert none (E.image Option.some) :=
        hL (Finset.mem_filter.mp hu).2
      simpa using hsu
    · rintro ⟨E, ⟨hE, hLE⟩, rfl⟩
      refine ⟨⟨E, hE, rfl⟩, ?_⟩
      intro x hx
      cases x with
      | none => exact Finset.mem_insert_self none _
      | some u =>
        exact Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem Option.some (hLE (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hx⟩)))
  rw [hfilt, Finset.sum_image (fun _ _ _ _ h => insert_none_image_some_injective h)]
  refine Finset.sum_congr rfl fun E _ => ?_
  simp [barMeasure, projOpt_insert_none]

lemma degNu_liftOpt_rhoMeasure_of_none_mem [Fintype U] [DecidableEq U]
    (ℱ : Finset (Finset U)) (ρ : Finset U → ℝ) {L : Finset (Option U)} (hnone : none ∈ L) :
    degNu (liftOpt ℱ) (rhoMeasure ρ) L = 0 := by
  unfold degNu liftOpt
  refine Finset.sum_eq_zero fun E hE => ?_
  exfalso
  rcases Finset.mem_filter.mp hE with ⟨hEim, hLE⟩
  rcases Finset.mem_image.mp hEim with ⟨F, _, rfl⟩
  have := hLE hnone
  simp at this

lemma degNu_liftOpt_rhoMeasure_of_none_notMem [Fintype U] [DecidableEq U]
    (ℱ : Finset (Finset U)) (ρ : Finset U → ℝ) {L : Finset (Option U)} (hnone : none ∉ L) :
    degNu (liftOpt ℱ) (rhoMeasure ρ) L = degNu ℱ ρ (projOpt L) := by
  unfold degNu liftOpt
  have hfilt : (ℱ.image (Finset.image Option.some)).filter (L ⊆ ·) =
      (ℱ.filter (projOpt L ⊆ ·)).image (Finset.image Option.some) := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨E, hE, rfl⟩, hL⟩
      refine ⟨E, ⟨hE, ?_⟩, rfl⟩
      intro u hu
      have := hL (Finset.mem_filter.mp hu).2
      simpa using this
    · rintro ⟨E, ⟨hE, hLE⟩, rfl⟩
      refine ⟨⟨E, hE, rfl⟩, ?_⟩
      intro x hx
      cases x with
      | none => exact absurd hx hnone
      | some u =>
        exact Finset.mem_image_of_mem Option.some (hLE (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hx⟩))
  rw [hfilt, Finset.sum_image (fun _ _ _ _ h => image_some_injective h)]
  refine Finset.sum_congr rfl fun E _ => ?_
  have hnot : (none : Option U) ∉ E.image Option.some := by simp
  simp [rhoMeasure, hnot, projOpt_image_some]

lemma degNu_union_combined [Fintype U] [DecidableEq U]
    (π : V → U) (𝒢 : Finset (Finset V)) (ℱ : Finset (Finset U))
    (ρ μ : Finset U → ℝ) (L : Finset (Option U)) :
    degNu (piV π 𝒢 ∪ liftOpt ℱ) (fun E => rhoMeasure ρ E + barMeasure μ E) L =
      degNu (liftOpt ℱ) (rhoMeasure ρ) L + degNu (piV π 𝒢) (barMeasure μ) L := by
  unfold degNu
  rw [Finset.filter_union, Finset.sum_union
    (Finset.disjoint_filter_filter (disjoint_piV_liftOpt π 𝒢 ℱ))]
  have h1 : ∑ E ∈ (piV π 𝒢).filter (L ⊆ ·), (rhoMeasure ρ E + barMeasure μ E) =
      ∑ E ∈ (piV π 𝒢).filter (L ⊆ ·), barMeasure μ E := by
    refine Finset.sum_congr rfl fun E hE => ?_
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hE).1 with ⟨G, _, rfl⟩
    simp [rhoMeasure]
  have h2 : ∑ E ∈ (liftOpt ℱ).filter (L ⊆ ·), (rhoMeasure ρ E + barMeasure μ E) =
      ∑ E ∈ (liftOpt ℱ).filter (L ⊆ ·), rhoMeasure ρ E := by
    refine Finset.sum_congr rfl fun E hE => ?_
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hE).1 with ⟨F, _, rfl⟩
    have hnot : (none : Option U) ∉ F.image Option.some := by simp
    simp [barMeasure, hnot]
  rw [h1, h2, add_comm]

/-- Claim 7.7 (`stmt:lambdaBarMuQEqualityLambdaMuQ`): exact decomposition of `Λ_p(barMeasure μ)`. -/
lemma lambdaP_piV_barMeasure [Fintype U] [DecidableEq U]
    (π : V → U) (𝒢 : Finset (Finset V)) (μ : Finset U → ℝ) {p : ℝ} (hp : 0 < p) :
    lambdaP (piV π 𝒢) (barMeasure μ) p =
      (1 + p⁻¹) * lambdaP (imageHypergraph π 𝒢) μ p +
      (p ^ 2)⁻¹ * ∑ u : U, (degNu (imageHypergraph π 𝒢) μ {u}) ^ 2 := by
  let S_all := Finset.univ.filter (fun L : Finset (Option U) => 2 ≤ L.card)
  let S0 := S_all.filter (fun L => none ∉ L)
  let S1 := S_all.filter (fun L => none ∈ L ∧ L.card = 2)
  let S2 := S_all.filter (fun L => none ∈ L ∧ 3 ≤ L.card)
  have hpart : S_all = S0 ∪ (S1 ∪ S2) := by
    ext L
    simp only [S_all, S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h2
      by_cases hn : none ∈ L
      · by_cases hc : L.card = 2
        · exact Or.inr (Or.inl ⟨h2, hn, hc⟩)
        · exact Or.inr (Or.inr ⟨h2, hn, by omega⟩)
      · exact Or.inl ⟨h2, hn⟩
    · rintro (⟨h2, _⟩ | ⟨h2, _⟩ | ⟨h2, _⟩) <;> exact h2
  have hd1 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro L h1 h2
    have c1 := (Finset.mem_filter.mp h1).2.2
    have c2 := (Finset.mem_filter.mp h2).2.2; omega
  have hd0 : Disjoint S0 (S1 ∪ S2) := by
    rw [Finset.disjoint_left]; intro L h0 h12
    have hnot := (Finset.mem_filter.mp h0).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact hnot (Finset.mem_filter.mp h1).2.1
    · exact hnot (Finset.mem_filter.mp h2).2.1
  change ∑ L ∈ S_all, (degNu (piV π 𝒢) (barMeasure μ) L) ^ 2 * (p ^ L.card)⁻¹ = _
  rw [hpart, Finset.sum_union hd0, Finset.sum_union hd1]
  -- Term 0: S0 bijects with {L₀ : Finset U | 2 ≤ L₀.card} via Option.some
  have hS0 : ∑ L ∈ S0, (degNu (piV π 𝒢) (barMeasure μ) L) ^ 2 * (p ^ L.card)⁻¹ =
      lambdaP (imageHypergraph π 𝒢) μ p := by
    have hbij : S0 = (Finset.univ.filter (fun L₀ : Finset U => 2 ≤ L₀.card)).image
        (Finset.image Option.some) := by
      ext L
      simp only [S0, S_all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h2, hnot⟩
        have hEq : (projOpt L).image Option.some = L := by
          ext x; cases x with
          | none => simp [hnot]
          | some u => simp [projOpt]
        have hcard : (projOpt L).card = L.card := by
          conv_rhs => rw [← hEq]
          rw [Finset.card_image_of_injective _ (Option.some_injective U)]
        exact ⟨projOpt L, by omega, hEq⟩
      · rintro ⟨L₀, h2, rfl⟩
        refine ⟨?_, by simp⟩
        rw [Finset.card_image_of_injective _ (Option.some_injective U)]; exact h2
    rw [hbij, Finset.sum_image (fun _ _ _ _ h => image_some_injective h)]
    unfold lambdaP
    refine Finset.sum_congr rfl fun L₀ _ => ?_
    rw [degNu_piV_barMeasure, projOpt_image_some, Finset.card_image_of_injective _ (Option.some_injective U)]
  -- Term 1: S1 bijects with U via u ↦ {none, some u}
  have hS1 : ∑ L ∈ S1, (degNu (piV π 𝒢) (barMeasure μ) L) ^ 2 * (p ^ L.card)⁻¹ =
      (p ^ 2)⁻¹ * ∑ u : U, (degNu (imageHypergraph π 𝒢) μ {u}) ^ 2 := by
    have hbij : S1 = Finset.univ.image (fun u : U => ({none, some u} : Finset (Option U))) := by
      ext L
      simp only [S1, S_all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨_, hnone, hcard2⟩
        have hcard_er : (L.erase none).card = 1 := by
          rw [Finset.card_erase_of_mem hnone, hcard2]
        rcases Finset.card_eq_one.mp hcard_er with ⟨x, hx⟩
        cases x with
        | none =>
          have : (none : Option U) ∈ L.erase none := hx ▸ Finset.mem_singleton_self none
          exact absurd this (Finset.notMem_erase none L)
        | some u =>
          refine ⟨u, ?_⟩
          rw [← Finset.insert_erase hnone, hx]
      · rintro ⟨u, rfl⟩
        have hne : (none : Option U) ≠ some u := by simp
        refine ⟨?_, Finset.mem_insert_self _ _, ?_⟩ <;> simp [Finset.card_pair hne]
    rw [hbij, Finset.sum_image]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hne : (none : Option U) ≠ some u := by simp
      have hproj : projOpt ({none, some u} : Finset (Option U)) = {u} := by
        ext x; simp [projOpt]
      rw [degNu_piV_barMeasure, hproj, Finset.card_pair hne, mul_comm]
    · intro u₁ _ u₂ _ hEq
      have hmem := Finset.ext_iff.mp hEq (some u₁)
      simp at hmem
      exact hmem
  -- Term 2: S2 bijects with {L₀ : Finset U | 2 ≤ L₀.card} via L₀ ↦ insert none (L₀.image some)
  have hS2 : ∑ L ∈ S2, (degNu (piV π 𝒢) (barMeasure μ) L) ^ 2 * (p ^ L.card)⁻¹ =
      p⁻¹ * lambdaP (imageHypergraph π 𝒢) μ p := by
    have hbij : S2 = (Finset.univ.filter (fun L₀ : Finset U => 2 ≤ L₀.card)).image
        (fun L₀ => insert none (L₀.image Option.some)) := by
      ext L
      simp only [S2, S_all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨_, hnone, hcard3⟩
        have hEq : insert none ((projOpt L).image Option.some) = L := by
          ext x; cases x with
          | none => simp [hnone]
          | some u => simp [projOpt]
        have hnot : (none : Option U) ∉ (projOpt L).image Option.some := by simp
        have hcard : (projOpt L).card + 1 = L.card := by
          conv_rhs => rw [← hEq]
          rw [Finset.card_insert_of_notMem hnot,
            Finset.card_image_of_injective _ (Option.some_injective U)]
        exact ⟨projOpt L, by omega, hEq⟩
      · rintro ⟨L₀, h2, rfl⟩
        have hnot : (none : Option U) ∉ L₀.image Option.some := by simp
        have hcard : (insert none (L₀.image Option.some)).card = L₀.card + 1 := by
          rw [Finset.card_insert_of_notMem hnot,
            Finset.card_image_of_injective _ (Option.some_injective U)]
        exact ⟨by omega, Finset.mem_insert_self _ _, by omega⟩
    rw [hbij, Finset.sum_image (fun _ _ _ _ h => insert_none_image_some_injective h)]
    unfold lambdaP
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L₀ _ => ?_
    have hnot : (none : Option U) ∉ L₀.image Option.some := by simp
    have hcard : (insert none (L₀.image Option.some)).card = L₀.card + 1 := by
      rw [Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injective _ (Option.some_injective U)]
    rw [degNu_piV_barMeasure, projOpt_insert_none, hcard, pow_succ p, mul_inv]
    ring
  rw [hS0, hS1, hS2]
  have _ := hp
  ring

/-- Expansion of `Λ_p(ρ + barMeasure μ)` on `piV π 𝒢 ∪ liftOpt ℱ` (Eq. `eq:changeFromUCupVToU`). -/
lemma lambdaP_union_combined [Fintype U] [DecidableEq U]
    (π : V → U) (𝒢 : Finset (Finset V)) (ℱ : Finset (Finset U))
    (ρ μ : Finset U → ℝ) (p : ℝ) :
    lambdaP (piV π 𝒢 ∪ liftOpt ℱ) (fun E => rhoMeasure ρ E + barMeasure μ E) p =
      lambdaP ℱ ρ p +
      2 * (∑ L ∈ Finset.univ.filter (fun L : Finset U => 2 ≤ L.card),
        degNu ℱ ρ L * degNu (imageHypergraph π 𝒢) μ L * (p ^ L.card)⁻¹) +
      lambdaP (piV π 𝒢) (barMeasure μ) p := by
  let S_all := Finset.univ.filter (fun L : Finset (Option U) => 2 ≤ L.card)
  let S0 := S_all.filter (fun L => none ∉ L)
  have hS0_bij : S0 = (Finset.univ.filter (fun L₀ : Finset U => 2 ≤ L₀.card)).image
      (Finset.image Option.some) := by
    ext L
    simp only [S0, S_all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h2, hnot⟩
      have hEq : (projOpt L).image Option.some = L := by
        ext x; cases x with
        | none => simp [hnot]
        | some u => simp [projOpt]
      have hcard : (projOpt L).card = L.card := by
        conv_rhs => rw [← hEq]
        rw [Finset.card_image_of_injective _ (Option.some_injective U)]
      exact ⟨projOpt L, by omega, hEq⟩
    · rintro ⟨L₀, h2, rfl⟩
      refine ⟨?_, by simp⟩
      rw [Finset.card_image_of_injective _ (Option.some_injective U)]; exact h2
  have hterm1 : ∑ L ∈ S_all, (degNu (liftOpt ℱ) (rhoMeasure ρ) L) ^ 2 * (p ^ L.card)⁻¹ =
      lambdaP ℱ ρ p := by
    have hsub : ∑ L ∈ S_all, (degNu (liftOpt ℱ) (rhoMeasure ρ) L) ^ 2 * (p ^ L.card)⁻¹ =
        ∑ L ∈ S0, (degNu (liftOpt ℱ) (rhoMeasure ρ) L) ^ 2 * (p ^ L.card)⁻¹ := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun L hL hnot => ?_
      have hnone : none ∈ L := by
        by_contra h
        exact hnot (Finset.mem_filter.mpr ⟨hL, h⟩)
      rw [degNu_liftOpt_rhoMeasure_of_none_mem ℱ ρ hnone]; simp
    rw [hsub, hS0_bij, Finset.sum_image (fun _ _ _ _ h => image_some_injective h)]
    unfold lambdaP
    refine Finset.sum_congr rfl fun L₀ _ => ?_
    have hnot : (none : Option U) ∉ L₀.image Option.some := by simp
    rw [degNu_liftOpt_rhoMeasure_of_none_notMem ℱ ρ hnot, projOpt_image_some,
      Finset.card_image_of_injective _ (Option.some_injective U)]
  have hterm2 : ∑ L ∈ S_all,
      degNu (liftOpt ℱ) (rhoMeasure ρ) L * degNu (piV π 𝒢) (barMeasure μ) L * (p ^ L.card)⁻¹ =
      ∑ L₀ ∈ Finset.univ.filter (fun L : Finset U => 2 ≤ L.card),
        degNu ℱ ρ L₀ * degNu (imageHypergraph π 𝒢) μ L₀ * (p ^ L₀.card)⁻¹ := by
    have hsub : ∑ L ∈ S_all,
        degNu (liftOpt ℱ) (rhoMeasure ρ) L * degNu (piV π 𝒢) (barMeasure μ) L * (p ^ L.card)⁻¹ =
        ∑ L ∈ S0,
        degNu (liftOpt ℱ) (rhoMeasure ρ) L * degNu (piV π 𝒢) (barMeasure μ) L * (p ^ L.card)⁻¹ := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun L hL hnot => ?_
      have hnone : none ∈ L := by
        by_contra h
        exact hnot (Finset.mem_filter.mpr ⟨hL, h⟩)
      rw [degNu_liftOpt_rhoMeasure_of_none_mem ℱ ρ hnone]; simp
    rw [hsub, hS0_bij, Finset.sum_image (fun _ _ _ _ h => image_some_injective h)]
    refine Finset.sum_congr rfl fun L₀ _ => ?_
    have hnot : (none : Option U) ∉ L₀.image Option.some := by simp
    rw [degNu_liftOpt_rhoMeasure_of_none_notMem ℱ ρ hnot, degNu_piV_barMeasure,
      projOpt_image_some, Finset.card_image_of_injective _ (Option.some_injective U)]
  change ∑ L ∈ S_all,
      (degNu (piV π 𝒢 ∪ liftOpt ℱ) (fun E => rhoMeasure ρ E + barMeasure μ E) L) ^ 2 *
        (p ^ L.card)⁻¹ = _
  rw [← hterm1, ← hterm2]
  change ∑ L ∈ S_all,
      (degNu (piV π 𝒢 ∪ liftOpt ℱ) (fun E => rhoMeasure ρ E + barMeasure μ E) L) ^ 2 *
        (p ^ L.card)⁻¹ =
    (∑ L ∈ S_all, (degNu (liftOpt ℱ) (rhoMeasure ρ) L) ^ 2 * (p ^ L.card)⁻¹) +
    2 * (∑ L ∈ S_all,
      degNu (liftOpt ℱ) (rhoMeasure ρ) L * degNu (piV π 𝒢) (barMeasure μ) L * (p ^ L.card)⁻¹) +
    (∑ L ∈ S_all, (degNu (piV π 𝒢) (barMeasure μ) L) ^ 2 * (p ^ L.card)⁻¹)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [degNu_union_combined]
  ring

/-! ### 2. Conditional Expectation & Binomial Counting Bounds -/

open Classical in
/-- Conditional expectation `𝔼[f(V_q) | Q(V_q)]` over the finite binomial distribution `V_q`. -/
noncomputable def condExpBinom [Fintype V] (q : ℝ) (Q : Finset V → Prop) (f : Finset V → ℝ) : ℝ :=
  (∑ A ∈ Finset.univ.filter Q, binomWeight q A * f A) / probBinom q Q

lemma condExpBinom_eq_sum_filter [Fintype V] (q : ℝ) (Q : Finset V → Prop) [DecidablePred Q]
    (f : Finset V → ℝ) :
    condExpBinom q Q f = (∑ A ∈ Finset.univ.filter Q, binomWeight q A * f A) / probBinom q Q := by
  unfold condExpBinom
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext A; simp

lemma condExpBinom_const [Fintype V] {q : ℝ} {Q : Finset V → Prop}
    (hQ : 0 < probBinom q Q) (c : ℝ) :
    condExpBinom q Q (fun _ => c) = c := by
  classical
  have hQne : (∑ A ∈ Finset.univ.filter Q, binomWeight q A) ≠ 0 := by
    rw [← probBinom_eq_sum_filter]
    exact hQ.ne'
  rw [condExpBinom_eq_sum_filter, probBinom_eq_sum_filter, ← Finset.sum_mul,
    mul_div_cancel_left₀ c hQne]

lemma condExpBinom_add [Fintype V] (q : ℝ) (Q : Finset V → Prop) (f g : Finset V → ℝ) :
    condExpBinom q Q (fun A => f A + g A) = condExpBinom q Q f + condExpBinom q Q g := by
  classical
  rw [condExpBinom_eq_sum_filter, condExpBinom_eq_sum_filter, condExpBinom_eq_sum_filter]
  have h : ∑ A ∈ Finset.univ.filter Q, binomWeight q A * (f A + g A) =
      (∑ A ∈ Finset.univ.filter Q, binomWeight q A * f A) +
      (∑ A ∈ Finset.univ.filter Q, binomWeight q A * g A) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A _ => mul_add _ _ _
  rw [h, add_div]

lemma condExpBinom_smul [Fintype V] (q : ℝ) (Q : Finset V → Prop) (c : ℝ) (f : Finset V → ℝ) :
    condExpBinom q Q (fun A => c * f A) = c * condExpBinom q Q f := by
  classical
  rw [condExpBinom_eq_sum_filter, condExpBinom_eq_sum_filter]
  have h : ∑ A ∈ Finset.univ.filter Q, binomWeight q A * (c * f A) =
      c * ∑ A ∈ Finset.univ.filter Q, binomWeight q A * f A := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ => by ring
  rw [h, mul_div_assoc]

lemma condExpBinom_sum [Fintype V] {ι : Type*} (s : Finset ι)
    (q : ℝ) (Q : Finset V → Prop) (f : ι → Finset V → ℝ) :
    condExpBinom q Q (fun A => ∑ i ∈ s, f i A) = ∑ i ∈ s, condExpBinom q Q (f i) := by
  classical
  simp only [condExpBinom_eq_sum_filter]
  rw [← Finset.sum_div]
  congr 1
  trans ∑ A ∈ Finset.univ.filter Q, ∑ i ∈ s, binomWeight q A * f i A
  · refine Finset.sum_congr rfl fun A _ => Finset.mul_sum _ _ _
  · exact Finset.sum_comm

lemma condExpBinom_indicator [Fintype V] (q : ℝ) (P Q : Finset V → Prop) [DecidablePred P] :
    condExpBinom q Q (fun A => if P A then (1 : ℝ) else 0) =
      condProbBinom q P Q := by
  classical
  unfold condProbBinom
  rw [condExpBinom_eq_sum_filter, probBinom_eq_sum_filter]
  congr 1
  have h : ∑ A ∈ Finset.univ.filter Q, binomWeight q A * (if P A then (1 : ℝ) else 0) =
      ∑ A ∈ Finset.univ.filter Q, if P A then binomWeight q A else 0 := by
    refine Finset.sum_congr rfl fun A _ => by split_ifs <;> ring
  rw [h, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext A; simp [and_comm]

lemma condExpBinom_mono [Fintype V] {q : ℝ} {Q : Finset V → Prop} {f g : Finset V → ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hQ : 0 < probBinom q Q)
    (hfg : ∀ A : Finset V, Q A → f A ≤ g A) :
    condExpBinom q Q f ≤ condExpBinom q Q g := by
  classical
  rw [condExpBinom_eq_sum_filter, condExpBinom_eq_sum_filter]
  refine div_le_div_of_nonneg_right ?_ hQ.le
  refine Finset.sum_le_sum fun A hA => ?_
  exact mul_le_mul_of_nonneg_left (hfg A (Finset.mem_filter.mp hA).2)
    (binomWeight_nonneg hq0 hq1 A)

lemma condExpBinom_lt [Fintype V] {q : ℝ} {Q : Finset V → Prop} {f g : Finset V → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hQ : 0 < probBinom q Q)
    (hfg : ∀ A : Finset V, Q A → f A < g A) :
    condExpBinom q Q f < condExpBinom q Q g := by
  classical
  rw [condExpBinom_eq_sum_filter, condExpBinom_eq_sum_filter]
  refine div_lt_div_of_pos_right ?_ hQ
  have hne : (Finset.univ.filter Q).Nonempty := by
    by_contra hemp
    rw [probBinom_eq_sum_filter, Finset.not_nonempty_iff_eq_empty.mp hemp] at hQ
    simp at hQ
  refine Finset.sum_lt_sum_of_nonempty hne fun A hA => ?_
  exact mul_lt_mul_of_pos_left (hfg A (Finset.mem_filter.mp hA).2) (binomWeight_pos hq0 hq1 A)

/-- Jensen's inequality for squares: `(𝔼[f | Q])^2 ≤ 𝔼[f^2 | Q]`. -/
lemma sq_condExpBinom_le [Fintype V] {q : ℝ} {Q : Finset V → Prop} (f : Finset V → ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hQ : 0 < probBinom q Q) :
    (condExpBinom q Q f) ^ 2 ≤ condExpBinom q Q (fun A => (f A) ^ 2) := by
  classical
  let S := Finset.univ.filter Q
  let a : Finset V → ℝ := fun A => Real.sqrt (binomWeight q A)
  let b : Finset V → ℝ := fun A => Real.sqrt (binomWeight q A) * f A
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S a b
  have hab : ∑ A ∈ S, a A * b A = ∑ A ∈ S, binomWeight q A * f A := by
    refine Finset.sum_congr rfl fun A _ => ?_
    dsimp [a, b]
    rw [← mul_assoc, ← sq, Real.sq_sqrt (binomWeight_nonneg hq0 hq1 A)]
  have ha2 : ∑ A ∈ S, (a A) ^ 2 = probBinom q Q := by
    unfold probBinom
    refine Finset.sum_congr rfl fun A _ => Real.sq_sqrt (binomWeight_nonneg hq0 hq1 A)
  have hb2 : ∑ A ∈ S, (b A) ^ 2 = ∑ A ∈ S, binomWeight q A * (f A) ^ 2 := by
    refine Finset.sum_congr rfl fun A _ => ?_
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt (binomWeight_nonneg hq0 hq1 A)]
  rw [hab, ha2, hb2] at hcs
  unfold condExpBinom
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hQ) hQ]
  nlinarith

/-- Binomial identity `∑_{A ⊆ S} x^{|A|} = (1 + x)^{|S|}`. -/
lemma sum_pow_card_powerset [DecidableEq V] (S : Finset V) (x : ℝ) :
    ∑ A ∈ S.powerset, x ^ A.card = (1 + x) ^ S.card := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hpart : (Finset.cons a s ha).powerset =
        s.powerset ∪ s.powerset.image (insert a) := by
      ext A
      simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hA
        by_cases haA : a ∈ A
        · right
          refine ⟨A.erase a, ?_, Finset.insert_erase haA⟩
          intro y hy
          rcases Finset.mem_cons.mp (hA (Finset.mem_of_mem_erase hy)) with rfl | hys
          · exact absurd rfl (Finset.ne_of_mem_erase hy)
          · exact hys
        · left
          intro y hy
          rcases Finset.mem_cons.mp (hA hy) with rfl | hys
          · exact absurd hy haA
          · exact hys
      · rintro (hAs | ⟨B, hBs, rfl⟩)
        · exact hAs.trans (Finset.subset_cons ha)
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyB
          · exact Finset.mem_cons_self y s
          · exact Finset.mem_cons_of_mem (hBs hyB)
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro A hAs hAim
      rcases Finset.mem_image.mp hAim with ⟨B, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hAs (Finset.mem_insert_self a B))
    rw [hpart, Finset.sum_union hdisj, Finset.sum_image]
    · have h2 : ∑ B ∈ s.powerset, x ^ (insert a B).card = x * ∑ B ∈ s.powerset, x ^ B.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
        rw [Finset.card_insert_of_notMem haB, pow_succ']
      rw [h2, ih, Finset.card_cons, pow_succ]
      ring
    · intro B₁ hB₁ B₂ hB₂ hEq
      have ha1 : a ∉ B₁ := fun h => ha (Finset.mem_powerset.mp hB₁ h)
      have ha2 : a ∉ B₂ := fun h => ha (Finset.mem_powerset.mp hB₂ h)
      have := congrArg (fun X => X.erase a) hEq
      simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this

/-- Elementary Chernoff-style bound on the number of subsets of size `≤ K`:
for `0 < x ≤ 1` and `K ≥ 0`, `|{S ⊆ V : |S| ≤ K}| ≤ exp(x |V| + K log(x⁻¹))`. -/
lemma card_subsets_le_exp [Fintype V] [DecidableEq V] {x K : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hK : 0 ≤ K) :
    ((Finset.univ.filter fun S : Finset V => (S.card : ℝ) ≤ K).card : ℝ) ≤
      Real.exp (x * (Fintype.card V : ℝ) + K * Real.log x⁻¹) := by
  let k : ℕ := Nat.floor K
  have hk_le_K : (k : ℝ) ≤ K := Nat.floor_le hK
  have hsub : Finset.univ.filter (fun S : Finset V => (S.card : ℝ) ≤ K) ⊆
      Finset.univ.filter (fun S : Finset V => S.card ≤ k) := by
    intro S hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ S, ?_⟩
    exact Nat.le_floor (Finset.mem_filter.mp hS).2
  have hcard1 : ((Finset.univ.filter fun S : Finset V => (S.card : ℝ) ≤ K).card : ℝ) ≤
      ((Finset.univ.filter fun S : Finset V => S.card ≤ k).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hmul : ((Finset.univ.filter fun S : Finset V => S.card ≤ k).card : ℝ) * x ^ k ≤
      (1 + x) ^ Fintype.card V := by
    calc
      ((Finset.univ.filter fun S : Finset V => S.card ≤ k).card : ℝ) * x ^ k
          = ∑ _S ∈ Finset.univ.filter (fun S : Finset V => S.card ≤ k), x ^ k := by
            simp [nsmul_eq_mul]
      _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset V => S.card ≤ k), x ^ S.card := by
            refine Finset.sum_le_sum fun S hS => ?_
            exact pow_le_pow_of_le_one hx0.le hx1 (Finset.mem_filter.mp hS).2
      _ ≤ ∑ S ∈ (Finset.univ : Finset V).powerset, x ^ S.card := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun S _ => Finset.mem_powerset.mpr (Finset.subset_univ S))
              (fun S _ _ => pow_nonneg hx0.le _)
      _ = (1 + x) ^ Fintype.card V := by
            rw [sum_pow_card_powerset, Finset.card_univ]
  have hdiv : ((Finset.univ.filter fun S : Finset V => S.card ≤ k).card : ℝ) ≤
      (1 + x) ^ Fintype.card V * (x⁻¹) ^ k := by
    have hxpos : 0 < x ^ k := pow_pos hx0 k
    rw [inv_pow]
    have := (le_div_iff₀ hxpos).mpr hmul
    rwa [div_eq_mul_inv] at this
  have h1x : (1 + x) ^ Fintype.card V ≤ Real.exp (x * (Fintype.card V : ℝ)) := by
    calc
      (1 + x) ^ Fintype.card V ≤ (Real.exp x) ^ Fintype.card V :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) _
      _ = Real.exp ((Fintype.card V : ℝ) * x) := (Real.exp_nat_mul x _).symm
      _ = Real.exp (x * (Fintype.card V : ℝ)) := by ring_nf
  have hxk : (x⁻¹) ^ k ≤ Real.exp (K * Real.log x⁻¹) := by
    have hlog_nn : 0 ≤ Real.log x⁻¹ := Real.log_nonneg ((one_le_inv₀ hx0).mpr hx1)
    calc
      (x⁻¹) ^ k = (Real.exp (Real.log x⁻¹)) ^ k := by rw [Real.exp_log (inv_pos.mpr hx0)]
      _ = Real.exp ((k : ℝ) * Real.log x⁻¹) := (Real.exp_nat_mul _ k).symm
      _ ≤ Real.exp (K * Real.log x⁻¹) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk_le_K hlog_nn)
  calc
    ((Finset.univ.filter fun S : Finset V => (S.card : ℝ) ≤ K).card : ℝ)
        ≤ (1 + x) ^ Fintype.card V * (x⁻¹) ^ k := le_trans hcard1 hdiv
    _ ≤ Real.exp (x * (Fintype.card V : ℝ)) * Real.exp (K * Real.log x⁻¹) :=
        mul_le_mul h1x hxk (pow_nonneg (inv_nonneg.mpr hx0.le) k) (Real.exp_pos _).le
    _ = Real.exp (x * (Fintype.card V : ℝ) + K * Real.log x⁻¹) := (Real.exp_add _ _).symm

/-! ### 3. Main Theorem of Section 7 (`stmt:containersForNonJanson`) -/

set_option maxHeartbeats 1200000 in
/-- **Theorem `stmt:containersForNonJanson`** (Section 7 of Aragão–Campos–Dahia–Filipe–Marciano,
`arXiv:2509.22629`):
Container family for sets `I ⊆ V` whose extensions `π_v(ℋ[I]) ∪ ℱ` are not `(p, R' + η R)`-Janson.
The container count satisfies `|𝒳| ≤ exp(3 q n log(4 / q))`, which gives the required bound in
`ExtensionLemma` with room to spare. -/
theorem containers_non_janson [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {r s : ℕ} {q p R R' η : ℝ}
    {ℱ : Finset (Finset U)} {ℋ : Finset (Finset V)} {π : V → U}
    (hr : 2 ≤ r) (hs : 1 ≤ s) (hsn : s ≤ Fintype.card V)
    (hq0 : 0 < q) (hq8 : q < 1 / 8)
    (hp0 : 0 < p) (hp_ub : p ≤ q / (2048 * (r : ℝ) * (s : ℝ) ^ 2))
    (hR_eq : R = (Fintype.card V : ℝ) * p / (64 * (r : ℝ)))
    (hR'0 : 0 ≤ R') (hR'_ub : R' ≤ R / 16)
    (hη_eq : η = p ^ 4 * (q / 2) ^ (4 * s))
    (hℱJ : IsJanson ℱ p R')
    (hunif : IsUniform ℋ s)
    (hpi_card : ∀ L : Finset V, (L.card : ℝ) ≤ 2 * ((L.image π).card : ℝ))
    (hpi_inj : ∀ E ∈ ℋ, (E.image π).card = E.card) :
    ∃ 𝒳 : Finset (Finset V),
      (𝒳.card : ℝ) ≤ Real.exp (3 * q * (Fintype.card V : ℝ) * Real.log (4 / q)) ∧
      (∀ I : Finset V,
        ¬ IsJanson (piV π (inducedHypergraph ℋ I) ∪ liftOpt ℱ) p (R' + η * R) →
        ∃ X ∈ 𝒳, I ⊆ X) ∧
      (∀ X ∈ 𝒳, (Fintype.card V : ℝ) / (8 * (r : ℝ)) ≤ (X.card : ℝ) →
        ∃ Y : Finset V, Y ⊆ X ∧
          (X.card : ℝ) - (Fintype.card V : ℝ) / (256 * (r : ℝ)) ≤ (Y.card : ℝ) ∧
          ¬ IsJanson (imageHypergraph π (inducedHypergraph ℋ Y)) p R) := by
  classical
  have hn_pos : 0 < Fintype.card V := lt_of_lt_of_le hs hsn
  have hnR_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn_pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hR_pos : 0 < R := by rw [hR_eq]; positivity
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  -- Define 𝒥' = {L ⊆ V : π_v(ℋ[L]) ∪ ℱ is (p, R' + η R)-Janson}
  let 𝒥' : Finset (Finset V) := Finset.univ.filter fun L : Finset V =>
    IsJanson (piV π (inducedHypergraph ℋ L) ∪ liftOpt ℱ) p (R' + η * R)
  -- Step 1: Apply containers_hardcore to 𝒥' with α = 1/2 and q
  obtain ⟨𝒯, φH, 𝒞H, h𝒯_mem, h𝒯_card, h𝒯_cov⟩ :=
    containers_hardcore 𝒥' hq0 (by linarith : q ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  -- Step 2: For each T ∈ 𝒯, let 𝒞'_T = layer (upSet (𝒞H T)) s and apply containers_non_janson_of_cover
  let ζ : ℝ := 1 / (256 * (r : ℝ))
  have hζ0 : 0 < ζ := by dsimp [ζ]; positivity
  have hζ1 : ζ ≤ 1 := by
    dsimp [ζ]; exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  have hp_cov_ub : p ≤ ζ / (8 * (s : ℝ) ^ 2) := by
    have hEq : ζ / (8 * (s : ℝ) ^ 2) = 1 / (2048 * (r : ℝ) * (s : ℝ) ^ 2) := by
      dsimp [ζ]; ring
    rw [hEq]
    refine le_trans hp_ub ?_
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hstep2 : ∀ T : Finset V,
      ∃ (𝒮 : Finset (Finset V)) (φC ψC : Finset V → Finset V),
        (∀ I : Finset V, IsIndepSet (layer (upSet (𝒞H T)) s) I →
          φC I ∈ 𝒮 ∧ φC I ⊆ I ∧ I ⊆ ψC (φC I)) ∧
        (∀ S ∈ 𝒮, (S.card : ℝ) ≤ 8 * (s : ℝ) ^ 2 * p * (Fintype.card V : ℝ) / ζ) ∧
        (∀ S ∈ 𝒮, ∀ ν : Finset V → ℝ,
          (∀ E ∈ inducedHypergraph (layer (upSet (𝒞H T)) s) (ψC S), 0 ≤ ν E) →
          (edgeMass (inducedHypergraph (layer (upSet (𝒞H T)) s) (ψC S)) ν) ^ 2 ≤
            ζ * p * ((ψC S).card : ℝ) *
              lambdaP (inducedHypergraph (layer (upSet (𝒞H T)) s) (ψC S)) ν p) := by
    intro T
    have hunifC : IsUniform (layer (upSet (𝒞H T)) s) s := fun E hE => (Finset.mem_filter.mp hE).2
    exact containers_non_janson_of_cover hs hunifC hζ0 hζ1 hp0 hp_cov_ub
  choose 𝒮T φCT ψCT hST_mem hST_card hST_nj using hstep2
  -- Define the container family 𝒳 = {ψCT T S : T ∈ 𝒯, S ∈ 𝒮T T}
  let 𝒳 : Finset (Finset V) := 𝒯.biUnion fun T => (𝒮T T).image (ψCT T)
  refine ⟨𝒳, ?_, ?_, ?_⟩
  · -- (0) Container count bound: |𝒳| ≤ exp(3 q n log(4 / q))
    have hcard_𝒳 : (𝒳.card : ℝ) ≤
        ((Finset.univ.filter fun T : Finset V => (T.card : ℝ) ≤ 2 * q * (Fintype.card V : ℝ)).card : ℝ) *
        ((Finset.univ.filter fun S : Finset V => (S.card : ℝ) ≤ q * (Fintype.card V : ℝ)).card : ℝ) := by
      have hT_sub : 𝒯 ⊆ Finset.univ.filter (fun T : Finset V => (T.card : ℝ) ≤ 2 * q * (Fintype.card V : ℝ)) := by
        intro T hT
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ T, ?_⟩
        have h := h𝒯_card T hT
        linarith [show q * (Fintype.card V : ℝ) / (1 / 2) = 2 * q * (Fintype.card V : ℝ) by ring]
      have hS_sub : ∀ T : Finset V,
          𝒮T T ⊆ Finset.univ.filter (fun S : Finset V => (S.card : ℝ) ≤ q * (Fintype.card V : ℝ)) := by
        intro T S hS
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ S, ?_⟩
        have h1 := hST_card T S hS
        have h2 : 8 * (s : ℝ) ^ 2 * p * (Fintype.card V : ℝ) / ζ =
            2048 * (r : ℝ) * (s : ℝ) ^ 2 * p * (Fintype.card V : ℝ) := by
          dsimp [ζ]; field_simp; ring
        have h3 : 2048 * (r : ℝ) * (s : ℝ) ^ 2 * p ≤ q := by
          have := (le_div_iff₀ (show (0 : ℝ) < 2048 * (r : ℝ) * (s : ℝ) ^ 2 by positivity)).mp hp_ub
          linarith
        have h4 : 2048 * (r : ℝ) * (s : ℝ) ^ 2 * p * (Fintype.card V : ℝ) ≤ q * (Fintype.card V : ℝ) :=
          mul_le_mul_of_nonneg_right h3 hnR_pos.le
        linarith
      have hbi : 𝒳.card ≤
          𝒯.card * (Finset.univ.filter (fun S : Finset V => (S.card : ℝ) ≤ q * (Fintype.card V : ℝ))).card := by
        calc
          𝒳.card ≤ ∑ T ∈ 𝒯, ((𝒮T T).image (ψCT T)).card := Finset.card_biUnion_le
          _ ≤ ∑ T ∈ 𝒯, (𝒮T T).card := Finset.sum_le_sum fun T _ => Finset.card_image_le
          _ ≤ ∑ _T ∈ 𝒯, (Finset.univ.filter (fun S : Finset V => (S.card : ℝ) ≤ q * (Fintype.card V : ℝ))).card :=
                Finset.sum_le_sum fun T _ => Finset.card_le_card (hS_sub T)
          _ = 𝒯.card * _ := by simp
      have hbi2 : 𝒳.card ≤
          (Finset.univ.filter (fun T : Finset V => (T.card : ℝ) ≤ 2 * q * (Fintype.card V : ℝ))).card *
          (Finset.univ.filter (fun S : Finset V => (S.card : ℝ) ≤ q * (Fintype.card V : ℝ))).card :=
        le_trans hbi (Nat.mul_le_mul_right _ (Finset.card_le_card hT_sub))
      exact_mod_cast hbi2
    have hT_exp := card_subsets_le_exp (V := V) (x := 2 * q) (K := 2 * q * (Fintype.card V : ℝ))
      (by linarith) (by linarith) (by positivity)
    have hS_exp := card_subsets_le_exp (V := V) (x := q) (K := q * (Fintype.card V : ℝ))
      hq0 (by linarith) (by positivity)
    have hprod : (𝒳.card : ℝ) ≤
        Real.exp ((2 * q * (Fintype.card V : ℝ) + 2 * q * (Fintype.card V : ℝ) * Real.log (2 * q)⁻¹) +
          (q * (Fintype.card V : ℝ) + q * (Fintype.card V : ℝ) * Real.log q⁻¹)) := by
      rw [Real.exp_add]
      exact le_trans hcard_𝒳 (mul_le_mul hT_exp hS_exp (Nat.cast_nonneg _) (Real.exp_pos _).le)
    refine le_trans hprod (Real.exp_le_exp.mpr ?_)
    -- Show exponent ≤ 3 * q * n * log(4 / q)
    have hlog2q : Real.log (2 * q)⁻¹ ≤ Real.log q⁻¹ :=
      Real.log_le_log (inv_pos.mpr (by linarith)) (inv_anti₀ hq0 (by linarith))
    have h1_lt_log4 : (1 : ℝ) ≤ Real.log 4 := by
      have hexp1 : Real.exp 1 ≤ 4 := by
        have := Real.exp_one_lt_d9
        linarith
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hexp1
    have hlog4q : Real.log (4 / q) = Real.log 4 + Real.log q⁻¹ := by
      rw [div_eq_mul_inv, Real.log_mul (by norm_num) (inv_pos.mpr hq0).ne']
    have hqn_nn : 0 ≤ q * (Fintype.card V : ℝ) := by positivity
    rw [hlog4q]
    nlinarith
  · -- (1) Containment: I not Janson → ∃ X ∈ 𝒳, I ⊆ X
    intro I hI_notJ
    -- First show I ∈ I(𝒥')
    have hI_ind : IsIndepSet 𝒥' I := by
      intro L hL hLI
      have hLJ : IsJanson (piV π (inducedHypergraph ℋ L) ∪ liftOpt ℱ) p (R' + η * R) :=
        (Finset.mem_filter.mp hL).2
      have hsub : piV π (inducedHypergraph ℋ L) ∪ liftOpt ℱ ⊆
          piV π (inducedHypergraph ℋ I) ∪ liftOpt ℱ := by
        refine Finset.union_subset_union_left (piV_mono π ?_)
        intro E hE
        rcases Finset.mem_filter.mp hE with ⟨hEℋ, hEL⟩
        exact Finset.mem_filter.mpr ⟨hEℋ, hEL.trans hLI⟩
      exact hI_notJ (isJanson_of_subset hsub hLJ)
    obtain ⟨hT_mem, _⟩ := h𝒯_mem I hI_ind
    let T := φH I
    have hI_indC : IsIndepSet (𝒞H T) I := (h𝒯_cov T hT_mem).2.2 I hI_ind rfl
    have hI_indC' : IsIndepSet (layer (upSet (𝒞H T)) s) I := by
      intro E hE hEI
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hE).1).2 with ⟨G, hG, hGE⟩
      exact hI_indC G hG (hGE.trans hEI)
    obtain ⟨hS_mem, _, hI_sub⟩ := hST_mem T I hI_indC'
    refine ⟨ψCT T (φCT T I), ?_, hI_sub⟩
    exact Finset.mem_biUnion.mpr ⟨T, hT_mem, Finset.mem_image_of_mem (ψCT T) hS_mem⟩
  · -- (2) Every large container X ∈ 𝒳 has a large subset Y ⊆ X with π(ℋ[Y]) not (p, R)-Janson
    intro X hX hX_card
    rcases Finset.mem_biUnion.mp hX with ⟨T, hT_mem, hX_im⟩
    rcases Finset.mem_image.mp hX_im with ⟨S, hS_mem, rfl⟩
    let X := ψCT T S
    by_contra hnone
    push Not at hnone
    -- Now for every Y ⊆ X with |Y| ≥ |X| - n / (256 r), π(ℋ[Y]) is (p, R)-Janson.
    -- Step A: Apply exists_janson_bounded_degSq on subtype ↥(X.image π)
    let U₀ := X.image π
    have hU₀_card : (Fintype.card V : ℝ) / (16 * (r : ℝ)) ≤ (U₀.card : ℝ) := by
      have hpiX := hpi_card X
      have hX_card' : (Fintype.card V : ℝ) / (8 * (r : ℝ)) ≤ (X.card : ℝ) := hX_card
      change (Fintype.card V : ℝ) / (16 * (r : ℝ)) ≤ ((X.image π).card : ℝ)
      linarith [show (Fintype.card V : ℝ) / (8 * (r : ℝ)) =
        2 * ((Fintype.card V : ℝ) / (16 * (r : ℝ))) by ring]
    have hU₀_pos : 0 < U₀.card := by
      by_contra h0
      have h0' : U₀.card = 0 := by omega
      rw [h0', Nat.cast_zero] at hU₀_card
      have : (0 : ℝ) < (Fintype.card V : ℝ) / (16 * (r : ℝ)) := by positivity
      linarith
    -- Lift ℋ_sub = imageHypergraph π (inducedHypergraph ℋ X) onto Fintype ↥U₀
    let 𝒢_U : Finset (Finset U) := imageHypergraph π (inducedHypergraph ℋ X)
    have h𝒢_sub_U₀ : ∀ E ∈ 𝒢_U, E ⊆ U₀ := by
      intro E hE
      rcases Finset.mem_image.mp hE with ⟨G, hG, rfl⟩
      exact Finset.image_subset_image (Finset.mem_filter.mp hG).2
    let liftSub (E : Finset U) : Finset U₀ := Finset.univ.filter fun u : U₀ => u.1 ∈ E
    let dropSub (E : Finset U₀) : Finset U := E.image Subtype.val
    have hdrop_lift : ∀ E : Finset U, E ⊆ U₀ → dropSub (liftSub E) = E := by
      intro E hE
      ext u
      simp only [dropSub, liftSub, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨x, hx, hxu⟩ => hxu ▸ hx, fun hu => ⟨⟨u, hE hu⟩, hu, rfl⟩⟩
    have hlift_drop : ∀ E : Finset U₀, liftSub (dropSub E) = E := by
      intro E
      ext u
      simp [dropSub, liftSub]
    let 𝒢_sub : Finset (Finset U₀) := 𝒢_U.image liftSub
    have hunif_sub : IsUniform 𝒢_sub s := by
      intro E hE
      rcases Finset.mem_image.mp hE with ⟨G, hG, rfl⟩
      rcases Finset.mem_image.mp hG with ⟨H, hH, rfl⟩
      have hHℋ := (Finset.mem_filter.mp hH).1
      have hcard_drop : (dropSub (liftSub (H.image π))).card = (liftSub (H.image π)).card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      rw [← hcard_drop, hdrop_lift _ (h𝒢_sub_U₀ _ hG), hpi_inj H hHℋ, hunif H hHℋ]
    -- Helper: Janson on U transfers to Janson on U₀ when hypergraph edges lie in U₀
    have hJ_transfer : ∀ 𝒦 : Finset (Finset U), (∀ E ∈ 𝒦, E ⊆ U₀) →
        IsJanson 𝒦 p R → IsJanson (𝒦.image liftSub) p R := by
      intro 𝒦 h𝒦sub hJ
      rcases hJ with hle | ⟨μ₀, hμ₀_nn, hμ₀_lam⟩
      · exact Or.inl hle
      · right
        let μ₁ : Finset U₀ → ℝ := fun E => μ₀ (dropSub E)
        have hlift_inj : Set.InjOn liftSub (𝒦 : Set (Finset U)) := by
          intro E₁ hE₁ E₂ hE₂ hEq
          have := congrArg dropSub hEq
          rwa [hdrop_lift E₁ (h𝒦sub E₁ hE₁), hdrop_lift E₂ (h𝒦sub E₂ hE₂)] at this
        have hmass : edgeMass (𝒦.image liftSub) μ₁ = edgeMass 𝒦 μ₀ := by
          unfold edgeMass
          rw [Finset.sum_image hlift_inj]
          refine Finset.sum_congr rfl fun E hE => ?_
          dsimp [μ₁]; rw [hdrop_lift E (h𝒦sub E hE)]
        have hdeg : ∀ L : Finset U₀, degNu (𝒦.image liftSub) μ₁ L = degNu 𝒦 μ₀ (dropSub L) := by
          intro L
          unfold degNu
          have hfilt : (𝒦.image liftSub).filter (L ⊆ ·) = (𝒦.filter (dropSub L ⊆ ·)).image liftSub := by
            ext F
            simp only [Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨E, hE, rfl⟩, hLF⟩
              refine ⟨E, ⟨hE, ?_⟩, rfl⟩
              intro u hu
              rcases Finset.mem_image.mp hu with ⟨x, hxL, rfl⟩
              exact (Finset.mem_filter.mp (hLF hxL)).2
            · rintro ⟨E, ⟨hE, hLE⟩, rfl⟩
              refine ⟨⟨E, hE, rfl⟩, ?_⟩
              intro x hxL
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hLE (Finset.mem_image_of_mem _ hxL)⟩
          rw [hfilt, Finset.sum_image (hlift_inj.mono (by intro E hE; exact (Finset.mem_filter.mp hE).1))]
          refine Finset.sum_congr rfl fun E hE => ?_
          dsimp [μ₁]; rw [hdrop_lift E (h𝒦sub E (Finset.mem_filter.mp hE).1)]
        have hlam_le : lambdaP (𝒦.image liftSub) μ₁ p ≤ lambdaP 𝒦 μ₀ p := by
          unfold lambdaP
          have hdrop_inj : Function.Injective dropSub := by
            intro A B hEq; have := congrArg liftSub hEq; simpa [hlift_drop] using this
          have hcard_drop : ∀ L : Finset U₀, (dropSub L).card = L.card :=
            fun L => Finset.card_image_of_injective _ Subtype.val_injective
          have hsum_eq : ∑ L ∈ Finset.univ.filter (fun L : Finset U₀ => 2 ≤ L.card),
              (degNu (𝒦.image liftSub) μ₁ L) ^ 2 * (p ^ L.card)⁻¹ =
              ∑ L' ∈ (Finset.univ.filter (fun L : Finset U₀ => 2 ≤ L.card)).image dropSub,
                (degNu 𝒦 μ₀ L') ^ 2 * (p ^ L'.card)⁻¹ := by
            rw [Finset.sum_image (fun _ _ _ _ h => hdrop_inj h)]
            refine Finset.sum_congr rfl fun L _ => by rw [hdeg L, hcard_drop L]
          rw [hsum_eq]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro L' hL'
            rcases Finset.mem_image.mp hL' with ⟨L, hL, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcard_drop L]; exact (Finset.mem_filter.mp hL).2⟩
          · intro L' _ _
            exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (pow_nonneg hp0.le _))
        refine ⟨μ₁, fun E hE => ?_, ?_⟩
        · rcases Finset.mem_image.mp hE with ⟨G, hG, rfl⟩
          dsimp [μ₁]; rw [hdrop_lift G (h𝒦sub G hG)]; exact hμ₀_nn G hG
        · rw [hmass]; exact lt_of_le_of_lt hlam_le hμ₀_lam
    -- Verify the hypothesis of exists_janson_bounded_degSq with β = 1 / (512 r)
    let β : ℝ := 1 / (512 * (r : ℝ))
    have hβ0 : 0 < β := by dsimp [β]; positivity
    have hsubJ : ∀ Wsub : Finset U₀,
        (1 - β) * (Fintype.card U₀ : ℝ) ≤ (Wsub.card : ℝ) →
        IsJanson (inducedHypergraph 𝒢_sub Wsub) p R := by
      intro Wsub hWsub
      let W : Finset U := dropSub Wsub
      let Y : Finset V := X.filter fun x => π x ∈ W
      have hY_sub : Y ⊆ X := Finset.filter_subset _ _
      have hW_card : W.card = Wsub.card := Finset.card_image_of_injective _ Subtype.val_injective
      have hW_sub_U₀ : W ⊆ U₀ := by
        intro u hu; rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩; exact x.2
      have himg_sdiff : (X \ Y).image π ⊆ U₀ \ W := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
        rcases Finset.mem_sdiff.mp hx with ⟨hxX, hxnotY⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem π hxX, ?_⟩
        intro hxW
        exact hxnotY (Finset.mem_filter.mpr ⟨hxX, hxW⟩)
      have hU₀_le_n : (U₀.card : ℝ) ≤ (Fintype.card V : ℝ) := by
        have : U₀.card ≤ X.card := Finset.card_image_le
        have : X.card ≤ Fintype.card V := Finset.card_le_univ X
        exact_mod_cast le_trans ‹U₀.card ≤ X.card› ‹X.card ≤ Fintype.card V›
      have hY_card : (X.card : ℝ) - (Fintype.card V : ℝ) / (256 * (r : ℝ)) ≤ (Y.card : ℝ) := by
        have h1 : ((X \ Y).card : ℝ) ≤ 2 * (((X \ Y).image π).card : ℝ) := hpi_card (X \ Y)
        have h2 : (((X \ Y).image π).card : ℝ) ≤ ((U₀ \ W).card : ℝ) := by
          exact_mod_cast Finset.card_le_card himg_sdiff
        have h3 : ((U₀ \ W).card : ℝ) = (U₀.card : ℝ) - (W.card : ℝ) := by
          have : (U₀ \ W).card + W.card = U₀.card := by
            rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
              Finset.sdiff_union_of_subset hW_sub_U₀]
          have hR3 : ((U₀ \ W).card : ℝ) + (W.card : ℝ) = (U₀.card : ℝ) := by exact_mod_cast this
          linarith
        have h4 : (Fintype.card U₀ : ℝ) = (U₀.card : ℝ) := by rw [Fintype.card_coe]
        rw [h4, ← hW_card] at hWsub
        have h5 : (U₀.card : ℝ) - (W.card : ℝ) ≤ β * (U₀.card : ℝ) := by linarith
        have h6 : 2 * β * (U₀.card : ℝ) ≤ (Fintype.card V : ℝ) / (256 * (r : ℝ)) := by
          dsimp [β]
          have hEq : 2 * (1 / (512 * (r : ℝ))) * (U₀.card : ℝ) =
              (U₀.card : ℝ) / (256 * (r : ℝ)) := by ring
          rw [hEq]
          exact div_le_div_of_nonneg_right hU₀_le_n (by positivity)
        have hXY : (Y.card : ℝ) + ((X \ Y).card : ℝ) = (X.card : ℝ) := by
          have : Y.card + (X \ Y).card = X.card := by
            rw [add_comm, ← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
              Finset.sdiff_union_of_subset hY_sub]
          exact_mod_cast this
        linarith
      have hYJ : IsJanson (imageHypergraph π (inducedHypergraph ℋ Y)) p R :=
        hnone Y hY_sub hY_card
      have hY_sub_U₀ : ∀ E ∈ imageHypergraph π (inducedHypergraph ℋ Y), E ⊆ U₀ := by
        intro E hE
        rcases Finset.mem_image.mp hE with ⟨G, hG, rfl⟩
        exact Finset.image_subset_image ((Finset.mem_filter.mp hG).2.trans hY_sub)
      have hJ_img := hJ_transfer _ hY_sub_U₀ hYJ
      refine isJanson_of_subset ?_ hJ_img
      intro F hF
      rcases Finset.mem_image.mp hF with ⟨E, hE, rfl⟩
      rcases Finset.mem_image.mp hE with ⟨G, hG, rfl⟩
      rcases Finset.mem_filter.mp hG with ⟨hGℋ, hGY⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨G.image π, Finset.mem_image.mpr ⟨G, Finset.mem_filter.mpr ⟨hGℋ, hGY.trans hY_sub⟩, rfl⟩, rfl⟩, ?_⟩
      intro x hx
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).2 with ⟨v, hvG, hvx⟩
      have hvW : π v ∈ W := (Finset.mem_filter.mp (hGY hvG)).2
      rw [hvx] at hvW
      rcases Finset.mem_image.mp hvW with ⟨y, hyW, hyx⟩
      have hxy : x = y := Subtype.ext hyx.symm
      exact hxy ▸ hyW
    -- Invoke exists_janson_bounded_degSq on 𝒢_sub
    obtain ⟨μ_sub, hμs_nn, hμs_mass, hμs_lam, hμs_deg⟩ :=
      exists_janson_bounded_degSq hunif_sub hp0 hR_pos hβ0 (by rw [Fintype.card_coe]; exact hU₀_pos) hsubJ
    -- Push μ_sub back to μ : Finset U → ℝ supported on 𝒢_U = imageHypergraph π (ℋ[X])
    let μ : Finset U → ℝ := fun E => if E ⊆ U₀ then μ_sub (liftSub E) else 0
    have hμ_nn : ∀ E ∈ 𝒢_U, 0 ≤ μ E := fun E hE => by
      dsimp [μ]; rw [if_pos (h𝒢_sub_U₀ E hE)]
      exact hμs_nn (liftSub E) (Finset.mem_image_of_mem liftSub hE)
    have hlift_inj_U : Set.InjOn liftSub (𝒢_U : Set (Finset U)) := by
      intro E₁ hE₁ E₂ hE₂ hEq
      have := congrArg dropSub hEq
      rwa [hdrop_lift E₁ (h𝒢_sub_U₀ E₁ hE₁), hdrop_lift E₂ (h𝒢_sub_U₀ E₂ hE₂)] at this
    have hμ_mass : edgeMass 𝒢_U μ = Real.sqrt R := by
      rw [← hμs_mass]
      unfold edgeMass
      dsimp [𝒢_sub]
      rw [Finset.sum_image hlift_inj_U]
      refine Finset.sum_congr rfl fun E hE => ?_
      dsimp [μ]; rw [if_pos (h𝒢_sub_U₀ E hE)]
    have hμ_deg_eq : ∀ L : Finset U, L ⊆ U₀ → degNu 𝒢_U μ L = degNu 𝒢_sub μ_sub (liftSub L) := by
      intro L hLU₀
      unfold degNu
      have hfilt : 𝒢_sub.filter (liftSub L ⊆ ·) = (𝒢_U.filter (L ⊆ ·)).image liftSub := by
        ext F
        simp only [𝒢_sub, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨E, hE, rfl⟩, hLE⟩
          refine ⟨E, ⟨hE, ?_⟩, rfl⟩
          intro u hu
          have hu' : ⟨u, hLU₀ hu⟩ ∈ liftSub L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
          exact (Finset.mem_filter.mp (hLE hu')).2
        · rintro ⟨E, ⟨hE, hLE⟩, rfl⟩
          refine ⟨⟨E, hE, rfl⟩, ?_⟩
          intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hLE (Finset.mem_filter.mp hx).2⟩
      rw [hfilt, Finset.sum_image (hlift_inj_U.mono (by intro E hE; exact (Finset.mem_filter.mp hE).1))]
      refine Finset.sum_congr rfl fun E hE => ?_
      dsimp [μ]; rw [if_pos (h𝒢_sub_U₀ E (Finset.mem_filter.mp hE).1)]
    have hμ_deg_out : ∀ L : Finset U, ¬ L ⊆ U₀ → degNu 𝒢_U μ L = 0 := by
      intro L hnot
      unfold degNu
      refine Finset.sum_eq_zero fun E hE => ?_
      exfalso
      rcases Finset.mem_filter.mp hE with ⟨hE𝒢, hLE⟩
      exact hnot (hLE.trans (h𝒢_sub_U₀ E hE𝒢))
    have hμ_lam : lambdaP 𝒢_U μ p < 1 := by
      have hlam_eq : lambdaP 𝒢_U μ p = lambdaP 𝒢_sub μ_sub p := by
        unfold lambdaP
        let S_in := (Finset.univ.filter (fun L : Finset U => 2 ≤ L.card)).filter (· ⊆ U₀)
        have hsub_eq : ∑ L ∈ Finset.univ.filter (fun L : Finset U => 2 ≤ L.card),
            (degNu 𝒢_U μ L) ^ 2 * (p ^ L.card)⁻¹ =
            ∑ L ∈ S_in, (degNu 𝒢_U μ L) ^ 2 * (p ^ L.card)⁻¹ := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun L hL hnot => ?_
          have hnotU : ¬ L ⊆ U₀ := fun h => hnot (Finset.mem_filter.mpr ⟨hL, h⟩)
          rw [hμ_deg_out L hnotU]; simp
        rw [hsub_eq]
        have hbij : Finset.univ.filter (fun L : Finset U₀ => 2 ≤ L.card) = S_in.image liftSub := by
          ext F
          simp only [S_in, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro h2
            refine ⟨dropSub F, ⟨?_, ?_⟩, hlift_drop F⟩
            · rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact h2
            · intro u hu; rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩; exact x.2
          · rintro ⟨L, ⟨h2, hLU₀⟩, rfl⟩
            have hc : (dropSub (liftSub L)).card = (liftSub L).card :=
              Finset.card_image_of_injective _ Subtype.val_injective
            rw [← hc, hdrop_lift L hLU₀]; exact h2
        rw [hbij, Finset.sum_image]
        · refine Finset.sum_congr rfl fun L hL => ?_
          have hLU₀ := (Finset.mem_filter.mp hL).2
          have hc : (liftSub L).card = L.card := by
            have := Finset.card_image_of_injective (liftSub L) Subtype.val_injective
            change (dropSub (liftSub L)).card = (liftSub L).card at this
            rw [hdrop_lift L hLU₀] at this
            exact this.symm
          rw [hμ_deg_eq L hLU₀, hc]
        · intro L₁ hL₁ L₂ hL₂ hEq
          have := congrArg dropSub hEq
          rwa [hdrop_lift L₁ (Finset.mem_filter.mp hL₁).2,
            hdrop_lift L₂ (Finset.mem_filter.mp hL₂).2] at this
      rw [hlam_eq]
      rw [hμs_mass, Real.sq_sqrt hR_pos.le, div_self hR_pos.ne'] at hμs_lam
      exact hμs_lam
    have hμ_degSq : ∑ u : U, (degNu 𝒢_U μ {u}) ^ 2 ≤
        16384 * (r : ℝ) ^ 2 * (s : ℝ) ^ 2 * R / (Fintype.card V : ℝ) := by
      have hsum_eq : ∑ u : U, (degNu 𝒢_U μ {u}) ^ 2 = ∑ u : U₀, (degNu 𝒢_sub μ_sub {u}) ^ 2 := by
        have h1 : ∑ u : U, (degNu 𝒢_U μ {u}) ^ 2 = ∑ u ∈ U₀, (degNu 𝒢_U μ {u}) ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ U₀) fun u _ hu => ?_
          rw [hμ_deg_out {u} (by simpa using hu)]; simp
        rw [h1, ← Finset.sum_coe_sort U₀]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hsing : liftSub ({u.1} : Finset U) = {u} := by
          ext x
          simp only [liftSub, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact Subtype.ext_iff.symm
        rw [hμ_deg_eq {u.1} (Finset.singleton_subset_iff.mpr u.2), hsing]
      rw [hsum_eq]
      rw [hμs_mass, Real.sq_sqrt hR_pos.le, Fintype.card_coe] at hμs_deg
      refine le_trans hμs_deg ?_
      have hU₀_posR : (0 : ℝ) < (U₀.card : ℝ) := Nat.cast_pos.mpr hU₀_pos
      have h1 : 2 * (s : ℝ) ^ 2 * R / (β * (U₀.card : ℝ)) =
          1024 * (r : ℝ) * (s : ℝ) ^ 2 * R / (U₀.card : ℝ) := by
        dsimp [β]; field_simp; ring
      rw [h1]
      have h2 : 1024 * (r : ℝ) * (s : ℝ) ^ 2 * R / (U₀.card : ℝ) ≤
          1024 * (r : ℝ) * (s : ℝ) ^ 2 * R / ((Fintype.card V : ℝ) / (16 * (r : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hU₀_card
      have h3 : 1024 * (r : ℝ) * (s : ℝ) ^ 2 * R / ((Fintype.card V : ℝ) / (16 * (r : ℝ))) =
          16384 * (r : ℝ) ^ 2 * (s : ℝ) ^ 2 * R / (Fintype.card V : ℝ) := by
        field_simp; ring
      linarith
    -- Step B: Pullback ν = μ ∘̂ π on ℋ[X] and split into ν' (on 𝒞'_T[X]) and ν'' (on ℋ' = ℋ[X] \ 𝒞'_T)
    let ℋX := inducedHypergraph ℋ X
    let ν := pullbackMeasure π ℋX μ
    have hν_nn : ∀ E ∈ ℋX, 0 ≤ ν E := fun E hE => pullbackMeasure_nonneg π ℋX hμ_nn hE
    have hpinj_X : ∀ E ∈ ℋX, (E.image π).card = E.card :=
      fun E hE => hpi_inj E (Finset.mem_filter.mp hE).1
    have hν_mass : edgeMass ℋX ν = Real.sqrt R := by
      rw [edgeMass_pullback, hμ_mass]
    have hν_lam : lambdaP ℋX ν p < 1 :=
      lt_of_le_of_lt (lambdaP_pullback_le π ℋX hμ_nn hpinj_X hp0) hμ_lam
    let 𝒞' := layer (upSet (𝒞H T)) s
    let ℋ' := ℋX \ 𝒞'
    let ν' : Finset V → ℝ := fun E => if E ∈ ℋX ∩ 𝒞' then ν E else 0
    -- Claim 7.3: e(ν') < e(ν) / 2
    have hν'_half : edgeMass ℋX ν' < Real.sqrt R / 2 := by
      -- Transfer ν' to inducedHypergraph 𝒞' X
      let 𝒞'X := inducedHypergraph 𝒞' X
      have hν'_nn_C : ∀ E ∈ 𝒞'X, 0 ≤ ν' E := fun E _ => by
        dsimp [ν']; split_ifs with h
        · exact hν_nn E (Finset.mem_inter.mp h).1
        · exact le_rfl
      have hmass_eq : edgeMass 𝒞'X ν' = edgeMass ℋX ν' := by
        unfold edgeMass
        have h1 : ∑ E ∈ 𝒞'X, ν' E = ∑ E ∈ ℋX ∩ 𝒞', ν E := by
          dsimp [ν']; rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext E; simp only [𝒞'X, ℋX, inducedHypergraph, Finset.mem_filter, Finset.mem_inter]
          tauto
        have h2 : ∑ E ∈ ℋX, ν' E = ∑ E ∈ ℋX ∩ 𝒞', ν E := by
          dsimp [ν']; rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext E; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
        rw [h1, h2]
      have hdeg_le : ∀ L : Finset V, degNu 𝒞'X ν' L ≤ degNu ℋX ν L := by
        intro L
        unfold degNu
        have h1 : ∑ E ∈ 𝒞'X.filter (L ⊆ ·), ν' E = ∑ E ∈ (ℋX ∩ 𝒞').filter (L ⊆ ·), ν E := by
          dsimp [ν']; rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext E; simp only [𝒞'X, ℋX, inducedHypergraph, Finset.mem_filter, Finset.mem_inter]
          tauto
        rw [h1]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun E hE _ => hν_nn E (Finset.mem_filter.mp hE).1)
        intro E hE
        rcases Finset.mem_filter.mp hE with ⟨hEint, hLE⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hEint).1, hLE⟩
      have hlam_le : lambdaP 𝒞'X ν' p ≤ lambdaP ℋX ν p := by
        unfold lambdaP
        refine Finset.sum_le_sum fun L _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (pow_nonneg hp0.le _))
        exact pow_le_pow_left₀ (degNu_nonneg hν'_nn_C L) (hdeg_le L) 2
      have hnj := hST_nj T S hS_mem ν' hν'_nn_C
      rw [hmass_eq] at hnj
      have hX_le_n : (X.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ X
      have hζpX_le : ζ * p * (X.card : ℝ) ≤ R / 4 := by
        rw [hR_eq]; dsimp [ζ]
        have : 1 / (256 * (r : ℝ)) * p * (X.card : ℝ) ≤ 1 / (256 * (r : ℝ)) * p * (Fintype.card V : ℝ) :=
          mul_le_mul_of_nonneg_left hX_le_n (by positivity)
        linarith [show 1 / (256 * (r : ℝ)) * p * (Fintype.card V : ℝ) =
          (Fintype.card V : ℝ) * p / (64 * (r : ℝ)) / 4 by ring]
      have hsq_lt : (edgeMass ℋX ν') ^ 2 < R / 4 := by
        have hlam_nn : 0 ≤ lambdaP 𝒞'X ν' p := lambdaP_nonneg hp0.le
        have h1 : (edgeMass ℋX ν') ^ 2 ≤ (R / 4) * lambdaP 𝒞'X ν' p :=
          le_trans hnj (mul_le_mul_of_nonneg_right hζpX_le hlam_nn)
        have h2 : (R / 4) * lambdaP 𝒞'X ν' p < (R / 4) * 1 :=
          mul_lt_mul_of_pos_left (lt_of_le_of_lt hlam_le hν_lam) (by positivity)
        linarith
      have hnn : 0 ≤ edgeMass ℋX ν' := edgeMass_nonneg fun E hE => by
        dsimp [ν']; split_ifs <;> [exact hν_nn E hE; exact le_rfl]
      have hsq_rhs : (Real.sqrt R / 2) ^ 2 = R / 4 := by
        rw [div_pow, Real.sq_sqrt hR_pos.le]; norm_num
      by_contra hge
      push Not at hge
      have hsq_ge : (Real.sqrt R / 2) ^ 2 ≤ (edgeMass ℋX ν') ^ 2 :=
        pow_le_pow_left₀ (by positivity) hge 2
      linarith
    -- Define μ'' as restriction of μ to π(ℋ'), prove e(μ'') > √R / 2
    let 𝒢' := imageHypergraph π ℋ'
    have h𝒢'_sub : 𝒢' ⊆ 𝒢_U := Finset.image_subset_image Finset.sdiff_subset
    have hμ''_half : Real.sqrt R / 2 < edgeMass 𝒢' μ := by
      have hmass_sdiff : Real.sqrt R / 2 < edgeMass ℋ' ν := by
        have hsum_split : edgeMass ℋX ν = edgeMass ℋ' ν + edgeMass ℋX ν' := by
          have h1 : edgeMass ℋX ν' = edgeMass (ℋX ∩ 𝒞') ν := by
            unfold edgeMass; dsimp [ν']; rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext E; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
          rw [h1]
          unfold edgeMass
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter ℋX 𝒞'), Finset.sdiff_union_inter]
        linarith [hν_mass, hν'_half]
      have hle_pull : edgeMass ℋ' ν ≤ edgeMass 𝒢' μ := by
        unfold edgeMass
        trans ∑ E' ∈ 𝒢', ∑ E ∈ ℋX.filter (fun F => F.image π = E'), ν E
        · rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.image π) (t := 𝒢')
            (fun E hE => Finset.mem_image_of_mem _ hE)]
          refine Finset.sum_le_sum fun E' _ => ?_
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun E hE _ => hν_nn E (Finset.mem_filter.mp hE).1)
          intro E hE
          rcases Finset.mem_filter.mp hE with ⟨hE', hEq⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hE').1, hEq⟩
        · refine le_of_eq (Finset.sum_congr rfl fun E' hE' => ?_)
          exact pullbackMeasure_sum_fiber π ℋX μ (h𝒢'_sub hE')
      linarith
    -- Step C: Conditional probability P'_q(E) > (q / 2)^s for all E ∈ 𝒢'
    let Q_ev : Finset V → Prop := IsIndepSet (nonStrictLink 𝒥' T)
    let Pq : Finset U → ℝ := fun E =>
      condProbBinom q (fun A => E ∈ imageHypergraph π (inducedHypergraph ℋ' A)) Q_ev
    have hPq_lb : ∀ E ∈ 𝒢', (q / 2) ^ s < Pq E := by
      intro E hE
      rcases Finset.mem_image.mp hE with ⟨E₀, hE₀, rfl⟩
      have hE₀_ℋX : E₀ ∈ ℋX := (Finset.mem_sdiff.mp hE₀).1
      have hE₀_notC' : E₀ ∉ 𝒞' := (Finset.mem_sdiff.mp hE₀).2
      have hE₀_card : E₀.card = s := hunif E₀ (Finset.mem_filter.mp hE₀_ℋX).1
      have hE₀_ne : E₀.Nonempty := Finset.card_pos.mp (by omega)
      have hE₀_notC : E₀ ∉ 𝒞H T := by
        intro hmem
        apply hE₀_notC'
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ E₀, E₀, hmem, Subset.rfl⟩, hE₀_card⟩
      have hcond_gt := (h𝒯_cov T hT_mem).2.1 E₀ hE₀_ne hE₀_notC
      have hpow_eq : (1 - (1 / 2 : ℝ)) ^ E₀.card * q ^ E₀.card = (q / 2) ^ s := by
        rw [hE₀_card, ← mul_pow]; congr 1; ring
      rw [hpow_eq] at hcond_gt
      have hden_nn : 0 ≤ probBinom q Q_ev := probBinom_nonneg hq0.le (by linarith) Q_ev
      have hle_Pq : condProbBinom q (fun A => E₀ ⊆ A) Q_ev ≤ Pq (E₀.image π) := by
        unfold condProbBinom Pq
        refine div_le_div_of_nonneg_right ?_ hden_nn
        rw [probBinom_eq_sum_filter, probBinom_eq_sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun A _ _ => binomWeight_nonneg hq0.le (by linarith) A)
        intro A hA
        rcases (Finset.mem_filter.mp hA).2 with ⟨hE₀A, hQA⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ A, ?_, hQA⟩
        exact Finset.mem_image.mpr ⟨E₀, Finset.mem_filter.mpr ⟨hE₀, hE₀A⟩, rfl⟩
      exact lt_of_lt_of_le hcond_gt hle_Pq
    have h𝒢'_ne : 𝒢'.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hμ''_half
      simp only [edgeMass, Finset.sum_empty] at hμ''_half
      linarith [Real.sqrt_pos.mpr hR_pos]
    have hQ_pos : 0 < probBinom q Q_ev := by
      rcases h𝒢'_ne with ⟨E, hE⟩
      have h1 := hPq_lb E hE
      have hpos : 0 < Pq E := lt_trans (pow_pos (by positivity) s) h1
      by_contra hle0
      have h0 : probBinom q Q_ev = 0 :=
        le_antisymm (le_of_not_gt hle0) (probBinom_nonneg hq0.le (by linarith) Q_ev)
      unfold Pq condProbBinom at hpos
      rw [h0, div_zero] at hpos
      exact lt_irrefl 0 hpos
    -- Step D: Random measure μ_q(A) and witness ρ on ℱ
    let γ : ℝ := Real.sqrt (8 * η)
    have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (by positivity)
    have hγ_sq : γ ^ 2 = 8 * η := Real.sq_sqrt (by positivity)
    have hη_lt : η < 1 / 128 := by
      rw [hη_eq]
      have hp_lt1 : p < 1 / 2048 := by
        have h1 : (1 : ℝ) ≤ (r : ℝ) * (s : ℝ) ^ 2 := by nlinarith
        have h2 : q / (2048 * (r : ℝ) * (s : ℝ) ^ 2) < 1 / 2048 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith
      have hq2_le1 : (q / 2) ^ (4 * s) ≤ 1 :=
        pow_le_one₀ (by positivity) (by linarith)
      have hp4 : p ^ 4 < 1 / 128 := by
        have h1 : p ≤ 1 / 2048 := hp_lt1.le
        have h2 : p ^ 4 ≤ (1 / 2048 : ℝ) ^ 4 := pow_le_pow_left₀ hp0.le h1 4
        norm_num at h2
        linarith only [h2]
      have hmul := mul_le_mul_of_nonneg_left hq2_le1 (pow_nonneg hp0.le 4)
      linarith only [hp4, hmul]
    have hγ_lt : γ < 1 / 4 := by
      have : γ ^ 2 < (1 / 4 : ℝ) ^ 2 := by rw [hγ_sq]; norm_num; linarith only [hη_lt]
      nlinarith only [this, hγ_pos]
    -- Witness ρ on ℱ with e(ρ) = √R' and Λ_p(ρ) < 1
    have hex_ρ : ∃ ρ : Finset U → ℝ, (∀ E ∈ ℱ, 0 ≤ ρ E) ∧ edgeMass ℱ ρ = Real.sqrt R' ∧
        lambdaP ℱ ρ p < 1 := by
      by_cases hR'pos : 0 < R'
      · obtain ⟨ρ, hρ_nn, hρ_mass, hρ_lam⟩ := isJanson_normalised hp0 hR'pos (Real.sqrt_pos.mpr hR'pos) hℱJ
        rw [Real.sq_sqrt hR'pos.le, div_self hR'pos.ne'] at hρ_lam
        exact ⟨ρ, hρ_nn, hρ_mass, hρ_lam⟩
      · have hR'0' : R' = 0 := le_antisymm (le_of_not_gt hR'pos) hR'0
        refine ⟨fun _ => 0, fun _ _ => le_rfl, ?_, ?_⟩
        · simp [edgeMass, hR'0']
        · have hlam0 : lambdaP ℱ (fun _ => 0) p = 0 := by simp [lambdaP, degNu]
          linarith
    obtain ⟨ρ, hρ_nn, hρ_mass, hρ_lam⟩ := hex_ρ
    -- Define random measure μ_q(A, E) on 𝒢'
    let μq : Finset V → Finset U → ℝ := fun A E =>
      if E ∈ imageHypergraph π (inducedHypergraph ℋ' A) then μ E * (γ / Pq E) else 0
    have hμq_nn : ∀ A E, E ∈ 𝒢' → 0 ≤ μq A E := fun A E hE => by
      dsimp [μq]; split_ifs
      · exact mul_nonneg (hμ_nn E (h𝒢'_sub hE))
          (div_nonneg hγ_pos.le (lt_trans (pow_pos (by positivity) s) (hPq_lb E hE)).le)
      · exact le_rfl
    -- Deterministic upper bound: μq A E ≤ γ * (q/2)^{-s} * μ E for all E ∈ 𝒢'
    let Cq : ℝ := γ * ((q / 2) ^ s)⁻¹
    have hCq_pos : 0 < Cq := mul_pos hγ_pos (inv_pos.mpr (pow_pos (by positivity) s))
    have hμq_le : ∀ A E, E ∈ 𝒢' → μq A E ≤ Cq * μ E := by
      intro A E hE
      dsimp [μq, Cq]
      split_ifs
      · have h1 : γ / Pq E ≤ γ * ((q / 2) ^ s)⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left
            (inv_anti₀ (pow_pos (by positivity) s) (hPq_lb E hE).le) hγ_pos.le
        have h2 := mul_le_mul_of_nonneg_left h1 (hμ_nn E (h𝒢'_sub hE))
        linarith
      · exact mul_nonneg hCq_pos.le (hμ_nn E (h𝒢'_sub hE))
    -- Degree & Lambda deterministic bounds
    have hdeg_μq_le : ∀ A (L : Finset U), degNu 𝒢' (μq A) L ≤ Cq * degNu 𝒢_U μ L := by
      intro A L
      unfold degNu
      rw [Finset.mul_sum]
      calc
        ∑ E ∈ 𝒢'.filter (L ⊆ ·), μq A E
            ≤ ∑ E ∈ 𝒢'.filter (L ⊆ ·), Cq * μ E :=
              Finset.sum_le_sum fun E hE => hμq_le A E (Finset.mem_filter.mp hE).1
        _ ≤ ∑ E ∈ 𝒢_U.filter (L ⊆ ·), Cq * μ E :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ h𝒢'_sub)
                (fun E hE _ => mul_nonneg hCq_pos.le (hμ_nn E (Finset.mem_filter.mp hE).1))
    have hlam_μq_le : ∀ A, lambdaP 𝒢' (μq A) p ≤ Cq ^ 2 * lambdaP 𝒢_U μ p := by
      intro A
      unfold lambdaP
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun L _ => ?_
      have h1 : (degNu 𝒢' (μq A) L) ^ 2 ≤ (Cq * degNu 𝒢_U μ L) ^ 2 :=
        pow_le_pow_left₀ (degNu_nonneg (fun E hE => hμq_nn A E hE) L) (hdeg_μq_le A L) 2
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (pow_nonneg hp0.le L.card))
      linarith [show (Cq * degNu 𝒢_U μ L) ^ 2 * (p ^ L.card)⁻¹ =
        Cq ^ 2 * ((degNu 𝒢_U μ L) ^ 2 * (p ^ L.card)⁻¹) by ring]
    -- Claim 7.9: deterministic bound Λ_p(barMeasure (μq A)) < γ^2 / (2 √η)
    have hlam_bar_lt : ∀ A, lambdaP (piV π ℋ') (barMeasure (μq A)) p < γ ^ 2 / (2 * Real.sqrt η) := by
      intro A
      rw [lambdaP_piV_barMeasure π ℋ' (μq A) hp0]
      have hdegSq_A : ∑ u : U, (degNu 𝒢' (μq A) {u}) ^ 2 ≤
          Cq ^ 2 * (16384 * (r : ℝ) ^ 2 * (s : ℝ) ^ 2 * R / (Fintype.card V : ℝ)) := by
        calc
          ∑ u : U, (degNu 𝒢' (μq A) {u}) ^ 2
              ≤ ∑ u : U, (Cq * degNu 𝒢_U μ {u}) ^ 2 :=
                Finset.sum_le_sum fun u _ =>
                  pow_le_pow_left₀ (degNu_nonneg (fun E hE => hμq_nn A E hE) {u}) (hdeg_μq_le A {u}) 2
          _ = Cq ^ 2 * ∑ u : U, (degNu 𝒢_U μ {u}) ^ 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
          _ ≤ Cq ^ 2 * (16384 * (r : ℝ) ^ 2 * (s : ℝ) ^ 2 * R / (Fintype.card V : ℝ)) :=
                mul_le_mul_of_nonneg_left hμ_degSq (sq_nonneg Cq)
      have h1 : (1 + p⁻¹) * lambdaP 𝒢' (μq A) p < (1 + p⁻¹) * Cq ^ 2 := by
        have hlt1 : lambdaP 𝒢' (μq A) p < Cq ^ 2 := by
          calc
            lambdaP 𝒢' (μq A) p ≤ Cq ^ 2 * lambdaP 𝒢_U μ p := hlam_μq_le A
            _ < Cq ^ 2 * 1 := mul_lt_mul_of_pos_left hμ_lam (sq_pos_of_pos hCq_pos)
            _ = Cq ^ 2 := mul_one _
        exact mul_lt_mul_of_pos_left hlt1 (by positivity)
      have h2 : (p ^ 2)⁻¹ * ∑ u : U, (degNu 𝒢' (μq A) {u}) ^ 2 ≤
          Cq ^ 2 * (256 * (r : ℝ) * (s : ℝ) ^ 2 / p) := by
        have hsimp : (p ^ 2)⁻¹ * (Cq ^ 2 * (16384 * (r : ℝ) ^ 2 * (s : ℝ) ^ 2 * R / (Fintype.card V : ℝ))) =
            Cq ^ 2 * (256 * (r : ℝ) * (s : ℝ) ^ 2 / p) := by
          rw [hR_eq]; field_simp; ring
        have hmul := mul_le_mul_of_nonneg_left hdegSq_A (inv_nonneg.mpr (sq_nonneg p))
        linarith
      -- Bound (1 + p⁻¹ + 256 r s^2 / p) ≤ 1024 r s^2 / p ≤ 1 / (2 p^2)
      have h3 : (1 + p⁻¹) + 256 * (r : ℝ) * (s : ℝ) ^ 2 / p ≤ 1 / (2 * p ^ 2) := by
        have h2048 : 2048 * (r : ℝ) * (s : ℝ) ^ 2 * p ≤ q := by
          have := (le_div_iff₀ (show (0 : ℝ) < 2048 * (r : ℝ) * (s : ℝ) ^ 2 by positivity)).mp hp_ub
          linarith only [this]
        have hrs : (1 : ℝ) ≤ (r : ℝ) * (s : ℝ) ^ 2 := by nlinarith only [hr2, hs1]
        have hp_le1 : p ≤ 1 := by nlinarith only [hrs, h2048, hq8, hp0]
        have hnum : (1 + p⁻¹ + 256 * (r : ℝ) * (s : ℝ) ^ 2 / p) * (2 * p ^ 2) ≤ 1 := by
          have hEq : (1 + p⁻¹ + 256 * (r : ℝ) * (s : ℝ) ^ 2 / p) * (2 * p ^ 2) =
              2 * p ^ 2 + 2 * p + 512 * (r : ℝ) * (s : ℝ) ^ 2 * p := by
            field_simp; ring
          rw [hEq]
          nlinarith only [hp0, hp_le1, hrs, h2048, hq8]
        rwa [le_div_iff₀ (by positivity)]
      -- Note Cq^2 * (1 / (2 p^2)) = γ^2 / (2 √η)
      have hCq_sqrtη : Cq ^ 2 * (1 / (2 * p ^ 2)) = γ ^ 2 / (2 * Real.sqrt η) := by
        have hsqrtη : Real.sqrt η = p ^ 2 * (q / 2) ^ (2 * s) := by
          rw [hη_eq]
          have hrew : p ^ 4 * (q / 2) ^ (4 * s) = (p ^ 2 * (q / 2) ^ (2 * s)) ^ 2 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * s * 2 = 4 * s by omega]
          rw [hrew, Real.sqrt_sq (by positivity)]
        rw [hsqrtη]
        dsimp [Cq]
        rw [mul_pow, inv_pow, ← pow_mul]
        have h2s : s * 2 = 2 * s := Nat.mul_comm s 2
        rw [h2s]
        field_simp
      have hcomb : (1 + p⁻¹) * Cq ^ 2 + Cq ^ 2 * (256 * (r : ℝ) * (s : ℝ) ^ 2 / p) ≤
          Cq ^ 2 * (1 / (2 * p ^ 2)) := by
        have := mul_le_mul_of_nonneg_left h3 (sq_nonneg Cq)
        linarith
      linarith
    -- Step E: Expectations of e(barMeasure μq) and d_{μq}(L)
    have hexp_μq : ∀ E ∈ 𝒢', condExpBinom q Q_ev (fun A => μq A E) = γ * μ E := by
      intro E hE
      have hPq_pos : 0 < Pq E := lt_trans (pow_pos (by positivity) s) (hPq_lb E hE)
      have hrew : (fun A => μq A E) =
          (fun A => (μ E * (γ / Pq E)) * (if E ∈ imageHypergraph π (inducedHypergraph ℋ' A) then (1 : ℝ) else 0)) := by
        ext A; dsimp [μq]; split_ifs <;> ring
      rw [hrew, condExpBinom_smul, condExpBinom_indicator]
      change (μ E * (γ / Pq E)) * Pq E = γ * μ E
      field_simp [hPq_pos.ne']
    have hexp_mass : condExpBinom q Q_ev (fun A => edgeMass 𝒢' (μq A)) = γ * edgeMass 𝒢' μ := by
      unfold edgeMass
      rw [condExpBinom_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun E hE => hexp_μq E hE
    have hexp_deg : ∀ L : Finset U, condExpBinom q Q_ev (fun A => degNu 𝒢' (μq A) L) =
        γ * degNu 𝒢' μ L := by
      intro L
      unfold degNu
      rw [condExpBinom_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun E hE => hexp_μq E (Finset.mem_filter.mp hE).1
    -- Step F: Upper bound 𝔼[Λ_p(ρ + barMeasure μq) | Q] < 1 + 4 γ
    have hExp_lam_lt :
        condExpBinom q Q_ev (fun A =>
          lambdaP (piV π ℋ' ∪ liftOpt ℱ) (fun E => rhoMeasure ρ E + barMeasure (μq A) E) p) <
        1 + 4 * γ := by
      have hexp_eq :
          condExpBinom q Q_ev (fun A =>
            lambdaP (piV π ℋ' ∪ liftOpt ℱ) (fun E => rhoMeasure ρ E + barMeasure (μq A) E) p) =
          lambdaP ℱ ρ p +
          2 * γ * (∑ L ∈ Finset.univ.filter (fun L : Finset U => 2 ≤ L.card),
            degNu ℱ ρ L * degNu 𝒢' μ L * (p ^ L.card)⁻¹) +
          condExpBinom q Q_ev (fun A => lambdaP (piV π ℋ') (barMeasure (μq A)) p) := by
        have hf : (fun A => lambdaP (piV π ℋ' ∪ liftOpt ℱ) (fun E => rhoMeasure ρ E + barMeasure (μq A) E) p) =
            (fun A => (lambdaP ℱ ρ p +
              2 * (∑ L ∈ Finset.univ.filter (fun L : Finset U => 2 ≤ L.card),
                degNu ℱ ρ L * degNu 𝒢' (μq A) L * (p ^ L.card)⁻¹)) +
              lambdaP (piV π ℋ') (barMeasure (μq A)) p) := by
          ext A; exact lambdaP_union_combined π ℋ' ℱ ρ (μq A) p
        rw [hf, condExpBinom_add, condExpBinom_add, condExpBinom_const hQ_pos,
          condExpBinom_smul, condExpBinom_sum]
        have hsum_eq : ∑ L ∈ Finset.univ.filter (fun L : Finset U => 2 ≤ L.card),
            condExpBinom q Q_ev (fun A => degNu ℱ ρ L * degNu 𝒢' (μq A) L * (p ^ L.card)⁻¹) =
            γ * ∑ L ∈ Finset.univ.filter (fun L : Finset U => 2 ≤ L.card),
              degNu ℱ ρ L * degNu 𝒢' μ L * (p ^ L.card)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun L _ => ?_
          have hterm : (fun A => degNu ℱ ρ L * degNu 𝒢' (μq A) L * (p ^ L.card)⁻¹) =
              (fun A => (degNu ℱ ρ L * (p ^ L.card)⁻¹) * degNu 𝒢' (μq A) L) := by
            ext A; ring
          rw [hterm, condExpBinom_smul, hexp_deg L]
          ring
        rw [hsum_eq]
        ring
      rw [hexp_eq]
      -- Bound cross term ≤ 1 by Cauchy-Schwarz
      have hcross_le1 : ∑ L ∈ Finset.univ.filter (fun L : Finset U => 2 ≤ L.card),
          degNu ℱ ρ L * degNu 𝒢' μ L * (p ^ L.card)⁻¹ ≤ 1 := by
        let S2 := Finset.univ.filter (fun L : Finset U => 2 ≤ L.card)
        let a : Finset U → ℝ := fun L => degNu ℱ ρ L * Real.sqrt (p ^ L.card)⁻¹
        let b : Finset U → ℝ := fun L => degNu 𝒢' μ L * Real.sqrt (p ^ L.card)⁻¹
        have hab : ∑ L ∈ S2, a L * b L =
            ∑ L ∈ S2, degNu ℱ ρ L * degNu 𝒢' μ L * (p ^ L.card)⁻¹ := by
          refine Finset.sum_congr rfl fun L _ => ?_
          dsimp [a, b]
          have hsq := Real.sq_sqrt (inv_nonneg.mpr (pow_nonneg hp0.le L.card))
          calc
            degNu ℱ ρ L * Real.sqrt (p ^ L.card)⁻¹ * (degNu 𝒢' μ L * Real.sqrt (p ^ L.card)⁻¹)
                = degNu ℱ ρ L * degNu 𝒢' μ L * (Real.sqrt (p ^ L.card)⁻¹) ^ 2 := by ring
            _ = degNu ℱ ρ L * degNu 𝒢' μ L * (p ^ L.card)⁻¹ := by rw [hsq]
        have ha2 : ∑ L ∈ S2, (a L) ^ 2 = lambdaP ℱ ρ p := by
          unfold lambdaP
          refine Finset.sum_congr rfl fun L _ => ?_
          dsimp [a]; rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (pow_nonneg hp0.le _))]
        have hb2 : ∑ L ∈ S2, (b L) ^ 2 ≤ lambdaP 𝒢_U μ p := by
          unfold lambdaP
          refine Finset.sum_le_sum fun L _ => ?_
          dsimp [b]; rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (pow_nonneg hp0.le _))]
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (pow_nonneg hp0.le _))
          have hdle : degNu 𝒢' μ L ≤ degNu 𝒢_U μ L :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ h𝒢'_sub)
              (fun E hE _ => hμ_nn E (Finset.mem_filter.mp hE).1)
          exact pow_le_pow_left₀ (degNu_nonneg (fun E hE => hμ_nn E (h𝒢'_sub hE)) L) hdle 2
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq S2 a b
        rw [hab, ha2] at hcs
        have h1 : 0 ≤ lambdaP ℱ ρ p := lambdaP_nonneg hp0.le
        have h2 : 0 ≤ lambdaP 𝒢_U μ p := lambdaP_nonneg hp0.le
        have hprod1 : lambdaP ℱ ρ p * lambdaP 𝒢_U μ p ≤ 1 := by
          calc
            lambdaP ℱ ρ p * lambdaP 𝒢_U μ p ≤ 1 * 1 := mul_le_mul hρ_lam.le hμ_lam.le h2 zero_le_one
            _ = 1 := one_mul 1
        have hcs2 : (∑ L ∈ S2, degNu ℱ ρ L * degNu 𝒢' μ L * (p ^ L.card)⁻¹) ^ 2 ≤ 1 := by
          calc
            (∑ L ∈ S2, degNu ℱ ρ L * degNu 𝒢' μ L * (p ^ L.card)⁻¹) ^ 2
                ≤ lambdaP ℱ ρ p * ∑ L ∈ S2, (b L) ^ 2 := hcs
            _ ≤ lambdaP ℱ ρ p * lambdaP 𝒢_U μ p := mul_le_mul_of_nonneg_left hb2 h1
            _ ≤ 1 := hprod1
        by_contra hgt
        push Not at hgt
        have hgt2 : (1 : ℝ) < (∑ L ∈ S2, degNu ℱ ρ L * degNu 𝒢' μ L * (p ^ L.card)⁻¹) ^ 2 := by
          nlinarith only [hgt]
        linarith only [hcs2, hgt2]
      have hbar_exp : condExpBinom q Q_ev (fun A => lambdaP (piV π ℋ') (barMeasure (μq A)) p) <
          γ ^ 2 / (2 * Real.sqrt η) := by
        rw [← condExpBinom_const hQ_pos (γ ^ 2 / (2 * Real.sqrt η))]
        exact condExpBinom_lt hq0 (by linarith only [hq8]) hQ_pos fun A _ => hlam_bar_lt A
      have hγ_term : γ ^ 2 / (2 * Real.sqrt η) ≤ 2 * γ := by
        have hsq2 : γ ^ 2 / (2 * Real.sqrt η) = Real.sqrt 2 * γ := by
          have hγeq : γ = 2 * Real.sqrt 2 * Real.sqrt η := by
            dsimp [γ]
            rw [show (8 : ℝ) * η = (2 * Real.sqrt 2) ^ 2 * η by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring]
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
          rw [sq, hγeq]
          field_simp [(Real.sqrt_pos.mpr hη_pos).ne']
        rw [hsq2]
        have hs2 : Real.sqrt 2 ≤ 2 := by
          have : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
          have h4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith only [this, h4]
        have hmul := mul_le_mul_of_nonneg_right hs2 hγ_pos.le
        linarith only [hmul]
      have h2γ := mul_le_mul_of_nonneg_left hcross_le1 (by linarith only [hγ_pos] : 0 ≤ 2 * γ)
      linarith only [hρ_lam, h2γ, hbar_exp, hγ_term]
    -- Step G: Lower bound 𝔼[e(ρ + barMeasure μq)^2 | Q] > (1 + 4 γ) * (R' + η R)
    have hExp_mass_gt : (1 + 4 * γ) * (R' + η * R) <
        condExpBinom q Q_ev (fun A =>
          (edgeMass (piV π ℋ' ∪ liftOpt ℱ) (fun E => rhoMeasure ρ E + barMeasure (μq A) E)) ^ 2) := by
      have hExp_lin : Real.sqrt R' + γ * Real.sqrt R / 2 <
          condExpBinom q Q_ev (fun A =>
            edgeMass (piV π ℋ' ∪ liftOpt ℱ) (fun E => rhoMeasure ρ E + barMeasure (μq A) E)) := by
        have hf : (fun A => edgeMass (piV π ℋ' ∪ liftOpt ℱ) (fun E => rhoMeasure ρ E + barMeasure (μq A) E)) =
            (fun A => edgeMass ℱ ρ + edgeMass 𝒢' (μq A)) := by
          ext A; exact edgeMass_union_combined π ℋ' ℱ ρ (μq A)
        rw [hf, condExpBinom_add, condExpBinom_const hQ_pos, hexp_mass, hρ_mass]
        have hmul := mul_lt_mul_of_pos_left hμ''_half hγ_pos
        linarith only [hmul]
      have hjensen := sq_condExpBinom_le
        (fun A => edgeMass (piV π ℋ' ∪ liftOpt ℱ) (fun E => rhoMeasure ρ E + barMeasure (μq A) E))
        hq0.le (by linarith only [hq8]) hQ_pos
      have hsq_lt : (Real.sqrt R' + γ * Real.sqrt R / 2) ^ 2 <
          (condExpBinom q Q_ev (fun A =>
            edgeMass (piV π ℋ' ∪ liftOpt ℱ) (fun E => rhoMeasure ρ E + barMeasure (μq A) E))) ^ 2 :=
        pow_lt_pow_left₀ hExp_lin (by positivity) two_ne_zero
      have halg : (1 + 4 * γ) * (R' + η * R) < (Real.sqrt R' + γ * Real.sqrt R / 2) ^ 2 := by
        have h4R' : 4 * R' ≤ Real.sqrt R' * Real.sqrt R := by
          have h1 : (4 * R') ^ 2 ≤ (Real.sqrt R' * Real.sqrt R) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hR'0, Real.sq_sqrt hR_pos.le]
            nlinarith only [hR'0, hR'_ub]
          by_contra hlt
          push Not at hlt
          have h2 : (Real.sqrt R' * Real.sqrt R) ^ 2 < (4 * R') ^ 2 :=
            pow_lt_pow_left₀ hlt (mul_nonneg (Real.sqrt_nonneg R') (Real.sqrt_nonneg R)) two_ne_zero
          linarith only [h1, h2]
        have hexp1 : (Real.sqrt R' + γ * Real.sqrt R / 2) ^ 2 =
            R' + γ * (Real.sqrt R' * Real.sqrt R) + γ ^ 2 * R / 4 := by
          have h1 := Real.sq_sqrt hR'0
          have h2 := Real.sq_sqrt hR_pos.le
          nlinarith only [h1, h2]
        rw [hexp1]
        have hη_γ : η = γ ^ 2 / 8 := by linarith only [hγ_sq]
        rw [hη_γ]
        have hterm1 : 4 * γ * R' ≤ γ * (Real.sqrt R' * Real.sqrt R) := by
          have := mul_le_mul_of_nonneg_left h4R' hγ_pos.le
          linarith only [this]
        have hterm2 : (1 + 4 * γ) * (γ ^ 2 / 8 * R) < γ ^ 2 * R / 4 := by
          have hγ2R_pos : 0 < γ ^ 2 * R := mul_pos (sq_pos_of_pos hγ_pos) hR_pos
          have : (1 + 4 * γ) / 8 < 1 / 4 := by linarith only [hγ_lt]
          have hmul := mul_lt_mul_of_pos_right this hγ2R_pos
          linarith only [hmul]
        linarith only [hterm1, hterm2]
      linarith only [halg, hsq_lt, hjensen]
    -- Step H: Contradiction — for every A with Q_ev A, A ∈ I(𝒥'), so π_v(ℋ[A]) ∪ ℱ is NOT (p, R'+η R)-Janson!
    have hpointwise : ∀ A : Finset V, Q_ev A →
        (edgeMass (piV π ℋ' ∪ liftOpt ℱ) (fun E => rhoMeasure ρ E + barMeasure (μq A) E)) ^ 2 ≤
          (R' + η * R) *
            lambdaP (piV π ℋ' ∪ liftOpt ℱ) (fun E => rhoMeasure ρ E + barMeasure (μq A) E) p := by
      intro A hQA
      -- First: A ∈ I(𝒥')
      have hA_ind : IsIndepSet 𝒥' A := fun L hL hLA =>
        hQA (L \ T) (Finset.mem_image_of_mem _ hL) (Finset.sdiff_subset.trans hLA)
      -- Second: A ∉ 𝒥', so π_v(ℋ[A]) ∪ ℱ is NOT (p, R' + η R)-Janson
      have hA_notJ : ¬ IsJanson (piV π (inducedHypergraph ℋ A) ∪ liftOpt ℱ) p (R' + η * R) := by
        intro hJ
        exact hA_ind A (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hJ⟩) Subset.rfl
      -- Third: restrict combined measure to 𝒦_A = piV π (ℋ'[A]) ∪ liftOpt ℱ ⊆ piV π (ℋ[A]) ∪ liftOpt ℱ
      let 𝒦_A := piV π (inducedHypergraph ℋ' A) ∪ liftOpt ℱ
      have h𝒦_sub : 𝒦_A ⊆ piV π (inducedHypergraph ℋ A) ∪ liftOpt ℱ := by
        refine Finset.union_subset_union_left (piV_mono π ?_)
        intro E hE
        rcases Finset.mem_filter.mp hE with ⟨hEℋ', hEA⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hEℋ').1).1, hEA⟩
      have h𝒦_notJ : ¬ IsJanson 𝒦_A p (R' + η * R) :=
        fun hJ => hA_notJ (isJanson_of_subset h𝒦_sub hJ)
      -- Fourth: μq A vanishes outside imageHypergraph π (ℋ'[A]), so edgeMass and degNu match on 𝒦_A and piV π ℋ' ∪ liftOpt ℱ!
      let ν_comb : Finset (Option U) → ℝ := fun E => rhoMeasure ρ E + barMeasure (μq A) E
      have hν_comb_nn : ∀ E ∈ 𝒦_A, 0 ≤ ν_comb E := by
        intro E hE
        dsimp [ν_comb]
        rcases Finset.mem_union.mp hE with hE1 | hE2
        · rcases Finset.mem_image.mp hE1 with ⟨G, hG, rfl⟩
          have hG' := (Finset.mem_filter.mp hG).1
          simp only [rhoMeasure, barMeasure, Finset.mem_insert_self, not_true_eq_false, ↓reduceIte,
            zero_add, projOpt_insert_none]
          exact hμq_nn A (G.image π) (Finset.mem_image_of_mem _ hG')
        · rcases Finset.mem_image.mp hE2 with ⟨F, hF, rfl⟩
          have hnot : (none : Option U) ∉ F.image Option.some := by simp
          simp only [rhoMeasure, barMeasure, hnot, not_false_eq_true, ↓reduceIte, add_zero,
            projOpt_image_some]
          exact hρ_nn F hF
      have hmass_eq : edgeMass 𝒦_A ν_comb = edgeMass (piV π ℋ' ∪ liftOpt ℱ) ν_comb := by
        rw [edgeMass_union_combined, edgeMass_union_combined]
        congr 1
        unfold edgeMass
        refine Finset.sum_subset (Finset.image_subset_image (Finset.filter_subset _ _)) ?_
        intro E _ hnot
        dsimp [μq]; rw [if_neg hnot]
      have hdeg_eq : ∀ L : Finset (Option U),
          degNu 𝒦_A ν_comb L = degNu (piV π ℋ' ∪ liftOpt ℱ) ν_comb L := by
        intro L
        rw [degNu_union_combined, degNu_union_combined]
        congr 1
        rw [degNu_piV_barMeasure, degNu_piV_barMeasure]
        unfold degNu
        refine Finset.sum_subset
          (Finset.filter_subset_filter _ (Finset.image_subset_image (Finset.filter_subset _ _))) ?_
        intro E hE hnot
        have hnot_im : E ∉ imageHypergraph π (inducedHypergraph ℋ' A) := fun h =>
          hnot (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hE).2⟩)
        dsimp [μq]; rw [if_neg hnot_im]
      have hlam_eq : lambdaP 𝒦_A ν_comb p = lambdaP (piV π ℋ' ∪ liftOpt ℱ) ν_comb p := by
        unfold lambdaP
        exact Finset.sum_congr rfl fun L _ => by rw [hdeg_eq L]
      -- From ¬ IsJanson 𝒦_A p (R' + η R), get e^2 ≤ (R' + η R) * Λ_p
      have hR'η_pos : 0 < R' + η * R := by positivity
      have hge : (edgeMass 𝒦_A ν_comb) ^ 2 / (R' + η * R) ≤ lambdaP 𝒦_A ν_comb p := by
        by_contra hlt
        exact h𝒦_notJ (Or.inr ⟨ν_comb, hν_comb_nn, lt_of_not_ge hlt⟩)
      rw [hmass_eq, hlam_eq, div_le_iff₀ hR'η_pos, mul_comm] at hge
      exact hge
    -- Take conditional expectation of hpointwise to contradict hExp_lam_lt and hExp_mass_gt!
    have hExp_contra :
        condExpBinom q Q_ev (fun A =>
          (edgeMass (piV π ℋ' ∪ liftOpt ℱ) (fun E => rhoMeasure ρ E + barMeasure (μq A) E)) ^ 2) ≤
        (R' + η * R) *
          condExpBinom q Q_ev (fun A =>
            lambdaP (piV π ℋ' ∪ liftOpt ℱ) (fun E => rhoMeasure ρ E + barMeasure (μq A) E) p) := by
      rw [← condExpBinom_smul]
      exact condExpBinom_mono hq0.le (by linarith only [hq8]) hQ_pos hpointwise
    have hR'η_pos : 0 < R' + η * R := by positivity
    have hmul_lt := mul_lt_mul_of_pos_left hExp_lam_lt hR'η_pos
    linarith only [hExp_mass_gt, hExp_contra, hmul_lt]

end InducedRamsey
