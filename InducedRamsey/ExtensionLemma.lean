import InducedRamsey.Defs
import InducedRamsey.ContainersNonJanson

/-!
# Extension Lemma for Janson Collections (Section 5, `stmt:extensionOfJansonCollection`)

This file formalizes Lemma `stmt:extensionOfJansonCollection` of
Aragão–Campos–Dahia–Filipe–Marciano (`arXiv:2509.22629`):
given a fixed graph `G̃` on `U` (`|U| = m ≥ r^{300 k}`), a subgraph `G̃' ≤ G̃`, and a target graph
`F` on `Fin (s + 1)` (`1 ≤ s < k`) such that:
- `I_{F, G̃', G̃}` is `(p, R')`-Janson (`0 ≤ R' ≤ R / 16`, `R = m p / (32 r)`),
- `I_{F⁻, G̃', G̃}[W]` is `(p, R)`-Janson for every `W ⊆ U` with `|W| ≥ m / (8 r)`,

then among all `2^m` neighborhoods `B ⊆ U` of a new vertex `v = none : Option U`, at most a
fraction `exp(- m log 2 / (32 r))` admit a subgraph neighborhood `B' ⊆ B` with `|B'| ≥ m / (4 r)`
such that `I_{F, extendGraph G̃' B', extendGraph G̃ B}` is NOT `(p, R' + 1)`-Janson.
-/

open scoped BigOperators
open Finset

namespace InducedRamsey

variable {U : Type*}

/-! ### 1. Extending a Graph by One Vertex `none : Option U` -/

/-- Extend a graph `G₀` on `U` to `Option U` by connecting `none` to all vertices in `B : Finset U`. -/
def extendGraph (G₀ : SimpleGraph U) (B : Finset U) : SimpleGraph (Option U) where
  Adj x y :=
    match x, y with
    | some u, some w => G₀.Adj u w
    | none, some u => u ∈ B
    | some u, none => u ∈ B
    | none, none => False
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · exact (G₀.adj_comm _ _).mp h⟩
  loopless := ⟨fun x => by
    cases x <;> simp⟩

/-- The induced subgraph `F⁻` on `Fin s` obtained by deleting vertex `Fin.last s` from
`F : SimpleGraph (Fin (s + 1))`. -/
def deleteLast {s : ℕ} (F : SimpleGraph (Fin (s + 1))) : SimpleGraph (Fin s) :=
  F.comap Fin.castSucc

/-- Extend an embedding `φ : Fin s ↪ U` to `Fin (s + 1) ↪ Option U` sending `Fin.last s ↦ none`. -/
def extendEmb {s : ℕ} (φ : Fin s ↪ U) : Fin (s + 1) ↪ Option U where
  toFun := Fin.lastCases none (fun j => some (φ j))
  inj' a b h := by
    revert h
    refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b
    · intro _; rfl
    · intro h'; simp at h'
    · intro h'; simp at h'
    · intro h'
      simp only [Fin.lastCases_castSucc, Option.some.injEq] at h'
      exact congrArg Fin.castSucc (φ.injective h')

lemma image_extendEmb [DecidableEq U] {s : ℕ} (φ : Fin s ↪ U) :
    Finset.univ.image (extendEmb φ) = insert none ((Finset.univ.image φ).image Option.some) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  cases x with
  | none =>
    constructor
    · intro _; exact Or.inl rfl
    · intro _; exact ⟨Fin.last s, by simp [extendEmb]⟩
  | some u =>
    constructor
    · rintro ⟨a, ha⟩
      revert ha
      refine Fin.lastCases ?_ (fun j => ?_) a
      · intro h; simp [extendEmb] at h
      · intro h
        simp only [extendEmb, Function.Embedding.coeFn_mk, Fin.lastCases_castSucc,
          Option.some.injEq] at h
        exact Or.inr ⟨u, ⟨j, h⟩, rfl⟩
    · rintro (h | ⟨w, ⟨j, rfl⟩, hw⟩)
      · exact absurd h (Option.some_ne_none u)
      · injection hw with hw'
        exact ⟨j.castSucc, by simp [extendEmb, hw']⟩

lemma extendEmb_adj_iff {s : ℕ} {F : SimpleGraph (Fin (s + 1))} {G₀ : SimpleGraph U}
    {B : Finset U} {φ : Fin s ↪ U}
    (hφ : ∀ i j : Fin s, (deleteLast F).Adj i j ↔ G₀.Adj (φ i) (φ j))
    (hB : ∀ j : Fin s, F.Adj j.castSucc (Fin.last s) ↔ φ j ∈ B) :
    ∀ a b : Fin (s + 1), F.Adj a b ↔ (extendGraph G₀ B).Adj (extendEmb φ a) (extendEmb φ b) := by
  intro a b
  refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b
  · simp [extendEmb, extendGraph]
  · simp only [extendEmb, Function.Embedding.coeFn_mk, Fin.lastCases_last, Fin.lastCases_castSucc,
      extendGraph]
    rw [F.adj_comm]
    exact hB j
  · simp only [extendEmb, Function.Embedding.coeFn_mk, Fin.lastCases_last, Fin.lastCases_castSucc,
      extendGraph]
    exact hB i
  · simp only [extendEmb, Function.Embedding.coeFn_mk, Fin.lastCases_castSucc, extendGraph]
    exact hφ i j

/-! ### 2. Auxiliary Hypergraph `ℋ` on `U × Bool` and Observations 3.2, 5.2 -/

/-- Slice `A^{(b)} = {u ∈ U : (u, b) ∈ A}` of a subset `A ⊆ U × Bool`. -/
def sliceBool [Fintype U] [DecidableEq U] (A : Finset (U × Bool)) (b : Bool) : Finset U :=
  Finset.univ.filter fun u : U => (u, b) ∈ A

lemma card_eq_card_sliceBool [Fintype U] [DecidableEq U] (A : Finset (U × Bool)) :
    A.card = (sliceBool A false).card + (sliceBool A true).card := by
  have hpart : A = (sliceBool A false).image (·, false) ∪ (sliceBool A true).image (·, true) := by
    ext ⟨u, b⟩
    cases b <;> simp [sliceBool]
  have hdisj : Disjoint ((sliceBool A false).image (·, false)) ((sliceBool A true).image (·, true)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨u1, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨u2, _, hEq⟩
    exact Bool.noConfusion (congrArg Prod.snd hEq)
  conv_lhs => rw [hpart]
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]

lemma card_le_two_mul_image_fst [Fintype U] [DecidableEq U] (L : Finset (U × Bool)) :
    (L.card : ℝ) ≤ 2 * ((L.image Prod.fst).card : ℝ) := by
  have h0 : sliceBool L false ⊆ L.image Prod.fst := by
    intro u hu
    exact Finset.mem_image.mpr ⟨(u, false), (Finset.mem_filter.mp hu).2, rfl⟩
  have h1 : sliceBool L true ⊆ L.image Prod.fst := by
    intro u hu
    exact Finset.mem_image.mpr ⟨(u, true), (Finset.mem_filter.mp hu).2, rfl⟩
  have hnat : L.card ≤ 2 * (L.image Prod.fst).card := by
    rw [card_eq_card_sliceBool]
    have c0 := Finset.card_le_card h0
    have c1 := Finset.card_le_card h1
    omega
  exact_mod_cast hnat

/-- Encoding `ι(B', B) = {(u, false) : u ∉ B} ∪ {(u, true) : u ∈ B'}` inside `U × Bool`. -/
def iotaEnc [Fintype U] [DecidableEq U] (B' B : Finset U) : Finset (U × Bool) :=
  (Finset.univ \ B).image (·, false) ∪ B'.image (·, true)

lemma sliceBool_iotaEnc_false [Fintype U] [DecidableEq U] (B' B : Finset U) :
    sliceBool (iotaEnc B' B) false = Finset.univ \ B := by
  ext u; simp [sliceBool, iotaEnc]

lemma sliceBool_iotaEnc_true [Fintype U] [DecidableEq U] (B' B : Finset U) :
    sliceBool (iotaEnc B' B) true = B' := by
  ext u; simp [sliceBool, iotaEnc]

/-- Number of subsets `B ⊆ U` satisfying `U \ B ⊆ X0` equals `2^{|X0|}`. -/
lemma card_nbhds_avoiding [Fintype U] [DecidableEq U] (X0 : Finset U) :
    (Finset.univ.filter fun B : Finset U => Finset.univ \ B ⊆ X0).card = 2 ^ X0.card := by
  have hbij : Finset.univ.filter (fun B : Finset U => Finset.univ \ B ⊆ X0) =
      X0.powerset.image (fun A => Finset.univ \ A) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_powerset]
    constructor
    · intro hsub
      refine ⟨Finset.univ \ B, hsub, ?_⟩
      ext u; simp
    · rintro ⟨A, hAX, rfl⟩
      intro u hu
      have huA : u ∈ A := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hu
        exact hu
      exact hAX huA
  rw [hbij, Finset.card_image_of_injOn, Finset.card_powerset]
  intro A₁ _ A₂ _ hEq
  ext u
  have hmem := Finset.ext_iff.mp hEq u
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hmem
  exact not_iff_not.mp hmem

/-! ### 3. Parameter Arithmetic Helpers -/

lemma nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

/-- Verify `1 ≤ η * R` in Lemma `stmt:extensionOfJansonCollection`. -/
lemma one_le_eta_mul_R {m k r s : ℕ} {p q R η : ℝ}
    (hr : 2 ≤ r) (hs : 1 ≤ s) (hsk : s < k)
    (hm : (r : ℝ) ^ (300 * k) ≤ (m : ℝ))
    (hp : p = 1 / (2 ^ 25 * (k : ℝ) ^ 2 * (r : ℝ) ^ 4))
    (hq : q = 1 / (2 ^ 15 * (r : ℝ) ^ 2))
    (hR : R = (m : ℝ) * p / (32 * (r : ℝ)))
    (hη : η = p ^ 4 * (q / 2) ^ (4 * s)) :
    1 ≤ η * R := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1 : 1 ≤ k := by omega
  have hsk_le : s ≤ k := by omega
  -- Rewrite η * R = m / D where D = (2^25 k^2 r^4)^5 * (2^16 r^2)^(4s) * 32 * r
  let D : ℝ := (2 ^ 25 * (k : ℝ) ^ 2 * (r : ℝ) ^ 4) ^ 5 *
    (2 ^ 16 * (r : ℝ) ^ 2) ^ (4 * s) * (32 * (r : ℝ))
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hηR_eq : η * R = (m : ℝ) / D := by
    rw [hη, hR, hp, hq]
    have hq2 : (1 / (2 ^ 15 * (r : ℝ) ^ 2)) / 2 = 1 / (2 ^ 16 * (r : ℝ) ^ 2) := by ring
    rw [hq2]
    dsimp [D]
    rw [div_pow, div_pow, one_pow, one_pow]
    field_simp
  rw [hηR_eq, one_le_div hD_pos]
  -- Bound D ≤ r^(300 * k) ≤ m
  have hk_le_rk : (k : ℝ) ≤ (r : ℝ) ^ k := by
    have h1 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast nat_le_two_pow k
    exact le_trans h1 (pow_le_pow_left₀ (by norm_num) hr2 k)
  have hD_simp : D = (2 : ℝ) ^ (130 + 64 * s) * (k : ℝ) ^ 10 * (r : ℝ) ^ (21 + 8 * s) := by
    dsimp [D]
    have h1 : (2 ^ 25 * (k : ℝ) ^ 2 * (r : ℝ) ^ 4) ^ 5 =
        (2 : ℝ) ^ 125 * (k : ℝ) ^ 10 * (r : ℝ) ^ 20 := by ring
    have h2 : (2 ^ 16 * (r : ℝ) ^ 2) ^ (4 * s) =
        (2 : ℝ) ^ (64 * s) * (r : ℝ) ^ (8 * s) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      congr 1 <;> congr 1 <;> ring
    rw [h1, h2]
    calc
      (2 : ℝ) ^ 125 * (k : ℝ) ^ 10 * (r : ℝ) ^ 20 * ((2 : ℝ) ^ (64 * s) * (r : ℝ) ^ (8 * s)) * (32 * (r : ℝ))
          = ((2 : ℝ) ^ 125 * (2 : ℝ) ^ 5 * (2 : ℝ) ^ (64 * s)) * (k : ℝ) ^ 10 *
              ((r : ℝ) ^ 20 * (r : ℝ) ^ 1 * (r : ℝ) ^ (8 * s)) := by ring
      _ = (2 : ℝ) ^ (130 + 64 * s) * (k : ℝ) ^ 10 * (r : ℝ) ^ (21 + 8 * s) := by
            rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
  have h2pow : (2 : ℝ) ^ (130 + 64 * s) ≤ (r : ℝ) ^ (194 * k) := by
    calc
      (2 : ℝ) ^ (130 + 64 * s) ≤ (r : ℝ) ^ (130 + 64 * s) :=
        pow_le_pow_left₀ (by norm_num) hr2 _
      _ ≤ (r : ℝ) ^ (194 * k) :=
        pow_le_pow_right₀ (by linarith) (by omega)
  have hkpow : (k : ℝ) ^ 10 ≤ (r : ℝ) ^ (10 * k) := by
    calc
      (k : ℝ) ^ 10 ≤ ((r : ℝ) ^ k) ^ 10 := pow_le_pow_left₀ hk_pos.le hk_le_rk 10
      _ = (r : ℝ) ^ (10 * k) := by rw [← pow_mul, Nat.mul_comm]
  have hrpow : (r : ℝ) ^ (21 + 8 * s) ≤ (r : ℝ) ^ (29 * k) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hD_le : D ≤ (r : ℝ) ^ (300 * k) := by
    rw [hD_simp]
    calc
      (2 : ℝ) ^ (130 + 64 * s) * (k : ℝ) ^ 10 * (r : ℝ) ^ (21 + 8 * s)
          ≤ (r : ℝ) ^ (194 * k) * (r : ℝ) ^ (10 * k) * (r : ℝ) ^ (29 * k) := by
            refine mul_le_mul (mul_le_mul h2pow hkpow (by positivity) (by positivity))
              hrpow (by positivity) (by positivity)
      _ = (r : ℝ) ^ (194 * k + 10 * k + 29 * k) := by rw [← pow_add, ← pow_add]
      _ ≤ (r : ℝ) ^ (300 * k) := pow_le_pow_right₀ (by linarith) (by omega)
  exact le_trans hD_le hm

/-- Exponent comparison in `ExtensionLemma`:
`3 * q * (2 m) * log(4 / q) - m * log 2 / (16 r) ≤ - m * log 2 / (32 r)`. -/
lemma extension_exponent_le {m r : ℕ} {q : ℝ}
    (hr : 2 ≤ r) (hq : q = 1 / (2 ^ 15 * (r : ℝ) ^ 2)) :
    3 * q * (2 * (m : ℝ)) * Real.log (4 / q) - (m : ℝ) * Real.log 2 / (16 * (r : ℝ)) ≤
      -(m : ℝ) * Real.log 2 / (32 * (r : ℝ)) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hlog2_lb : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog2_ub : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hlogr_ub : Real.log (r : ℝ) ≤ (r : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hr_pos
    linarith
  have hlog4q : Real.log (4 / q) ≤ 19 * (r : ℝ) := by
    have h4q : 4 / q = (2 : ℝ) ^ 17 * (r : ℝ) ^ 2 := by rw [hq]; field_simp; ring
    rw [h4q, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    nlinarith
  have hterm1 : 3 * q * (2 * (m : ℝ)) * Real.log (4 / q) ≤
      (114 / 32768 : ℝ) * ((m : ℝ) / (r : ℝ)) := by
    have h1 : 3 * q * (2 * (m : ℝ)) * Real.log (4 / q) ≤
        3 * q * (2 * (m : ℝ)) * (19 * (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog4q (by rw [hq]; positivity)
    have h2 : 3 * q * (2 * (m : ℝ)) * (19 * (r : ℝ)) =
        (114 / 32768 : ℝ) * ((m : ℝ) / (r : ℝ)) := by
      rw [hq]; field_simp; ring
    linarith
  have hterm2 : (114 / 32768 : ℝ) * ((m : ℝ) / (r : ℝ)) ≤
      (m : ℝ) * Real.log 2 / (32 * (r : ℝ)) := by
    have hmr : 0 ≤ (m : ℝ) / (r : ℝ) := by positivity
    have hcoef : (114 / 32768 : ℝ) ≤ Real.log 2 / 32 := by linarith
    calc
      (114 / 32768 : ℝ) * ((m : ℝ) / (r : ℝ))
          ≤ (Real.log 2 / 32) * ((m : ℝ) / (r : ℝ)) :=
            mul_le_mul_of_nonneg_right hcoef hmr
      _ = (m : ℝ) * Real.log 2 / (32 * (r : ℝ)) := by ring
  have hhalf : (m : ℝ) * Real.log 2 / (16 * (r : ℝ)) =
      2 * ((m : ℝ) * Real.log 2 / (32 * (r : ℝ))) := by ring
  have hneg : -(m : ℝ) * Real.log 2 / (32 * (r : ℝ)) =
      -((m : ℝ) * Real.log 2 / (32 * (r : ℝ))) := by ring
  linarith

/-! ### 4. Main Lemma of Section 5 (`stmt:extensionOfJansonCollection`) -/

open Classical in
/-- **Lemma `stmt:extensionOfJansonCollection`** (Section 5 of Aragão–Campos–Dahia–Filipe–Marciano,
`arXiv:2509.22629`):
Let `U` have `m = |U| ≥ r^{300 k}` vertices, `r ≥ 2`, `1 ≤ s < k`, `p = 1 / (2^25 k^2 r^4)`,
`R = m p / (32 r)`, `0 ≤ R' ≤ R / 16`.
Let `F` be a graph on `Fin (s + 1)` and `G̃' ≤ G̃` be graphs on `U` such that:
- `I_{F, G̃', G̃}` is `(p, R')`-Janson, and
- `I_{F⁻, G̃', G̃}[W]` is `(p, R)`-Janson for every `W ⊆ U` with `|W| ≥ m / (8 r)`.
Then the fraction of neighborhoods `B ⊆ U` (of a new vertex `none : Option U`) admitting a
subgraph neighborhood `B' ⊆ B` with `|B'| ≥ m / (4 r)` such that
`I_{F, extendGraph G̃' B', extendGraph G̃ B}` is NOT `(p, R' + 1)`-Janson is at most
`exp(- m log 2 / (32 r))` (`= 2^{-m / (32 r)}`). -/
theorem extension_lemma [Fintype U] [DecidableEq U]
    {k r s : ℕ} {p R R' : ℝ}
    {F : SimpleGraph (Fin (s + 1))} {Gtilde' Gtilde : SimpleGraph U}
    (hr : 2 ≤ r) (hs : 1 ≤ s) (hsk : s < k)
    (hm : (r : ℝ) ^ (300 * k) ≤ (Fintype.card U : ℝ))
    (hp : p = 1 / (2 ^ 25 * (k : ℝ) ^ 2 * (r : ℝ) ^ 4))
    (hR : R = (Fintype.card U : ℝ) * p / (32 * (r : ℝ)))
    (hR'0 : 0 ≤ R') (hR'_ub : R' ≤ R / 16)
    (hFJ : IsJanson (inducedCopies F Gtilde' Gtilde) p R')
    (hFminusJ : ∀ W : Finset U, (Fintype.card U : ℝ) / (8 * (r : ℝ)) ≤ (W.card : ℝ) →
      IsJanson (inducedHypergraph (inducedCopies (deleteLast F) Gtilde' Gtilde) W) p R) :
    let bad := Finset.univ.filter fun B : Finset U =>
      ∃ B' : Finset U, B' ⊆ B ∧ (Fintype.card U : ℝ) / (4 * (r : ℝ)) ≤ (B'.card : ℝ) ∧
        ¬ IsJanson (inducedCopies F (extendGraph Gtilde' B') (extendGraph Gtilde B)) p (R' + 1)
    (bad.card : ℝ) / (2 : ℝ) ^ Fintype.card U ≤
      Real.exp (-(Fintype.card U : ℝ) * Real.log 2 / (32 * (r : ℝ))) := by
  intro bad
  let m := Fintype.card U
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 < p := by rw [hp]; positivity
  have hm_ge_k : k ≤ m := by
    have h1 : (k : ℝ) ≤ (r : ℝ) ^ k :=
      le_trans (by exact_mod_cast nat_le_two_pow k) (pow_le_pow_left₀ (by norm_num) hr2 k)
    have h2 : (r : ℝ) ^ k ≤ (r : ℝ) ^ (300 * k) := pow_le_pow_right₀ (by linarith) (by omega)
    exact_mod_cast le_trans (le_trans h1 h2) hm
  have hm_pos : 0 < m := by omega
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  -- Step 1: Build the auxiliary s-uniform hypergraph ℋ on U × Bool
  let ℐ_minus := inducedCopies (deleteLast F) Gtilde' Gtilde
  let edgeOf (L : Finset U) : Finset (U × Bool) :=
    if h : ∃ φ : Fin s ↪ U, Finset.univ.image φ = L ∧
        (∀ i j : Fin s, (deleteLast F).Adj i j ↔ Gtilde'.Adj (φ i) (φ j)) ∧
        (∀ i j : Fin s, (deleteLast F).Adj i j ↔ Gtilde.Adj (φ i) (φ j)) then
      let φ := Classical.choose h
      Finset.univ.image fun j : Fin s => (φ j, decide (F.Adj j.castSucc (Fin.last s)))
    else ∅
  let ℋ : Finset (Finset (U × Bool)) := ℐ_minus.image edgeOf
  have hedgeOf_props : ∀ L ∈ ℐ_minus,
      (edgeOf L).card = s ∧
      (edgeOf L).image Prod.fst = L ∧
      ∃ φ : Fin s ↪ U, Finset.univ.image φ = L ∧
        (∀ i j : Fin s, (deleteLast F).Adj i j ↔ Gtilde'.Adj (φ i) (φ j)) ∧
        (∀ i j : Fin s, (deleteLast F).Adj i j ↔ Gtilde.Adj (φ i) (φ j)) ∧
        edgeOf L = Finset.univ.image fun j : Fin s =>
          (φ j, decide (F.Adj j.castSucc (Fin.last s))) := by
    intro L hL
    have hex : ∃ φ : Fin s ↪ U, Finset.univ.image φ = L ∧
        (∀ i j : Fin s, (deleteLast F).Adj i j ↔ Gtilde'.Adj (φ i) (φ j)) ∧
        (∀ i j : Fin s, (deleteLast F).Adj i j ↔ Gtilde.Adj (φ i) (φ j)) :=
      (Finset.mem_filter.mp hL).2.2
    let φ := Classical.choose hex
    have hφ := Classical.choose_spec hex
    have heq : edgeOf L = Finset.univ.image fun j : Fin s =>
        (φ j, decide (F.Adj j.castSucc (Fin.last s))) := by
      dsimp [edgeOf]; rw [dif_pos hex]
    have hinj : Function.Injective fun j : Fin s =>
        (φ j, decide (F.Adj j.castSucc (Fin.last s))) := fun i j h =>
      φ.injective (congrArg Prod.fst h)
    refine ⟨?_, ?_, φ, hφ.1, hφ.2.1, hφ.2.2, heq⟩
    · rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_fin]
    · rw [heq, Finset.image_image]
      simpa [Function.comp_def] using hφ.1
  have hunif : IsUniform ℋ s := by
    intro E hE
    rcases Finset.mem_image.mp hE with ⟨L, hL, rfl⟩
    exact (hedgeOf_props L hL).1
  have hpi_inj : ∀ E ∈ ℋ, (E.image Prod.fst).card = E.card := by
    intro E hE
    rcases Finset.mem_image.mp hE with ⟨L, hL, rfl⟩
    have hp := hedgeOf_props L hL
    rw [hp.1, hp.2.1, (Finset.mem_filter.mp hL).2.1]
  have himg_ℋ : imageHypergraph Prod.fst ℋ = ℐ_minus := by
    ext L
    simp only [imageHypergraph, ℋ, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨L', hL', rfl⟩, rfl⟩
      rw [(hedgeOf_props L' hL').2.1]; exact hL'
    · intro hL
      exact ⟨edgeOf L, ⟨L, hL, rfl⟩, (hedgeOf_props L hL).2.1⟩
  -- Observation 5.2 (`stmt:motivationForJprime`):
  -- For B' ⊆ B, piV Prod.fst (ℋ[ι(B', B)]) ∪ liftOpt (inducedCopies F Gtilde' Gtilde) ⊆ inducedCopies F (extendGraph Gtilde' B') (extendGraph Gtilde B)
  have hmotiv : ∀ B' B : Finset U, B' ⊆ B →
      piV Prod.fst (inducedHypergraph ℋ (iotaEnc B' B)) ∪
        liftOpt (inducedCopies F Gtilde' Gtilde) ⊆
      inducedCopies F (extendGraph Gtilde' B') (extendGraph Gtilde B) := by
    intro B' B hB'B E hE
    rcases Finset.mem_union.mp hE with hE1 | hE2
    · rcases Finset.mem_image.mp hE1 with ⟨G, hG, rfl⟩
      rcases Finset.mem_filter.mp hG with ⟨hGℋ, hGI⟩
      rcases Finset.mem_image.mp hGℋ with ⟨L, hL, rfl⟩
      obtain ⟨_, hfst, φ, hφimg, hφG', hφG, hedge⟩ := hedgeOf_props L hL
      rw [hfst]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, extendEmb φ, ?_, ?_, ?_⟩
      · have hnot : (none : Option U) ∉ L.image Option.some := by simp
        rw [Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ (Option.some_injective U), (Finset.mem_filter.mp hL).2.1]
      · rw [image_extendEmb, hφimg]
      · refine extendEmb_adj_iff hφG' fun j => ?_
        have hmem : (φ j, decide (F.Adj j.castSucc (Fin.last s))) ∈ iotaEnc B' B := by
          apply hGI
          rw [hedge]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
        by_cases hadj : F.Adj j.castSucc (Fin.last s)
        · simp only [hadj, decide_true, true_iff] at hmem ⊢
          have : φ j ∈ sliceBool (iotaEnc B' B) true := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
          rwa [sliceBool_iotaEnc_true] at this
        · simp only [hadj, decide_false, false_iff] at hmem ⊢
          have : φ j ∈ sliceBool (iotaEnc B' B) false := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
          rw [sliceBool_iotaEnc_false] at this
          exact fun hmem' => (Finset.mem_sdiff.mp this).2 (hB'B hmem')
      · refine extendEmb_adj_iff hφG fun j => ?_
        have hmem : (φ j, decide (F.Adj j.castSucc (Fin.last s))) ∈ iotaEnc B' B := by
          apply hGI
          rw [hedge]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
        by_cases hadj : F.Adj j.castSucc (Fin.last s)
        · simp only [hadj, decide_true, true_iff] at hmem ⊢
          have : φ j ∈ sliceBool (iotaEnc B' B) true := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
          rw [sliceBool_iotaEnc_true] at this
          exact hB'B this
        · simp only [hadj, decide_false, false_iff] at hmem ⊢
          have : φ j ∈ sliceBool (iotaEnc B' B) false := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
          rw [sliceBool_iotaEnc_false] at this
          exact (Finset.mem_sdiff.mp this).2
    · rcases Finset.mem_image.mp hE2 with ⟨L, hL, rfl⟩
      rcases (Finset.mem_filter.mp hL).2 with ⟨hLcard, φ, hφimg, hφG', hφG⟩
      let φ' : Fin (s + 1) ↪ Option U := φ.trans ⟨Option.some, Option.some_injective U⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, φ', ?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (Option.some_injective U), hLcard]
      · ext x; simp [φ', ← hφimg]
      · intro a b; exact hφG' a b
      · intro a b; exact hφG a b
  -- Step 2: Apply containers_non_janson with V = U × Bool (|V| = 2m), q = 1 / (2^15 r^2)
  let q : ℝ := 1 / (2 ^ 15 * (r : ℝ) ^ 2)
  let η : ℝ := p ^ 4 * (q / 2) ^ (4 * s)
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq8 : q < 1 / 8 := by
    dsimp [q]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hcardV : Fintype.card (U × Bool) = 2 * m := by
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm]
  have hcardVR : (Fintype.card (U × Bool) : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hcardV
  have hsn : s ≤ Fintype.card (U × Bool) := by omega
  have hp_ub : p ≤ q / (2048 * (r : ℝ) * (s : ℝ) ^ 2) := by
    rw [hp]; dsimp [q]
    have hq_div : 1 / (2 ^ 15 * (r : ℝ) ^ 2) / (2048 * (r : ℝ) * (s : ℝ) ^ 2) =
        1 / (2 ^ 26 * (s : ℝ) ^ 2 * (r : ℝ) ^ 3) := by ring
    rw [hq_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have hskR : (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : s ≤ k)
    have hs2 : (s : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ hs_pos.le hskR 2
    have h1 : (2 : ℝ) ^ 26 * (s : ℝ) ^ 2 * (r : ℝ) ^ 3 ≤ (2 : ℝ) ^ 26 * (k : ℝ) ^ 2 * (r : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 (by norm_num)) (by positivity)
    have h2 : (2 : ℝ) ^ 26 * (k : ℝ) ^ 2 * (r : ℝ) ^ 3 ≤ (2 : ℝ) ^ 25 * (k : ℝ) ^ 2 * (r : ℝ) ^ 4 := by
      have hfac1 : (2 : ℝ) ^ 26 * (k : ℝ) ^ 2 * (r : ℝ) ^ 3 =
          ((2 : ℝ) ^ 25 * (k : ℝ) ^ 2 * (r : ℝ) ^ 3) * 2 := by ring
      have hfac2 : (2 : ℝ) ^ 25 * (k : ℝ) ^ 2 * (r : ℝ) ^ 4 =
          ((2 : ℝ) ^ 25 * (k : ℝ) ^ 2 * (r : ℝ) ^ 3) * (r : ℝ) := by ring
      rw [hfac1, hfac2]
      exact mul_le_mul_of_nonneg_left hr2 (by positivity)
    linarith
  have hR_V : R = (Fintype.card (U × Bool) : ℝ) * p / (64 * (r : ℝ)) := by
    rw [hR, hcardVR]; ring
  obtain ⟨𝒳, h𝒳_card, h𝒳_cont, h𝒳_nonJ⟩ :=
    containers_non_janson (V := U × Bool) (U := U) hr hs hsn hq0 hq8 hp0 hp_ub hR_V hR'0 hR'_ub
      rfl hFJ hunif card_le_two_mul_image_fst hpi_inj
  -- Step 3: Filter to 𝒳' = {X ∈ 𝒳 : |X^{(1)}| ≥ m / (4 r)}
  let 𝒳' := 𝒳.filter fun X => (m : ℝ) / (4 * (r : ℝ)) ≤ ((sliceBool X true).card : ℝ)
  have hηR_ge1 : 1 ≤ η * R := one_le_eta_mul_R hr hs hsk hm hp rfl hR rfl
  -- Every B ∈ bad has U \ B ⊆ X^{(0)} for some X ∈ 𝒳'
  have hbad_cover : bad ⊆ 𝒳'.biUnion fun X =>
      Finset.univ.filter fun B : Finset U => Finset.univ \ B ⊆ sliceBool X false := by
    intro B hB
    rcases (Finset.mem_filter.mp hB).2 with ⟨B', hB'B, hB'card, hnotJ⟩
    have hnotJ_sub : ¬ IsJanson
        (piV Prod.fst (inducedHypergraph ℋ (iotaEnc B' B)) ∪ liftOpt (inducedCopies F Gtilde' Gtilde))
        p (R' + η * R) := by
      intro hJ
      have hJ1 : IsJanson
          (piV Prod.fst (inducedHypergraph ℋ (iotaEnc B' B)) ∪ liftOpt (inducedCopies F Gtilde' Gtilde))
          p (R' + 1) := isJanson_mono hp0 le_rfl (by linarith) hJ
      exact hnotJ (isJanson_of_subset (hmotiv B' B hB'B) hJ1)
    obtain ⟨X, hX𝒳, hIX⟩ := h𝒳_cont (iotaEnc B' B) hnotJ_sub
    have hsub1 : B' ⊆ sliceBool X true := by
      rw [← sliceBool_iotaEnc_true B' B]
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hIX (Finset.mem_filter.mp hu).2⟩
    have hsub0 : Finset.univ \ B ⊆ sliceBool X false := by
      rw [← sliceBool_iotaEnc_false B' B]
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hIX (Finset.mem_filter.mp hu).2⟩
    have hX_in_𝒳' : X ∈ 𝒳' := by
      refine Finset.mem_filter.mpr ⟨hX𝒳, ?_⟩
      have hc : (B'.card : ℝ) ≤ ((sliceBool X true).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub1
      linarith
    exact Finset.mem_biUnion.mpr ⟨X, hX_in_𝒳', Finset.mem_filter.mpr ⟨Finset.mem_univ B, hsub0⟩⟩
  -- Step 4: Claim 5.5 — for every X ∈ 𝒳', |X^{(0)}| ≤ (1 - 1 / (16 r)) m
  have hX0_ub : ∀ X ∈ 𝒳', ((sliceBool X false).card : ℝ) ≤ (1 - 1 / (16 * (r : ℝ))) * (m : ℝ) := by
    intro X hX
    rcases Finset.mem_filter.mp hX with ⟨hX𝒳, hX1_ge⟩
    have hX_large : (Fintype.card (U × Bool) : ℝ) / (8 * (r : ℝ)) ≤ (X.card : ℝ) := by
      rw [hcardVR, card_eq_card_sliceBool]
      push_cast
      have h2eq : 2 * (m : ℝ) / (8 * (r : ℝ)) = (m : ℝ) / (4 * (r : ℝ)) := by ring
      linarith [Nat.cast_nonneg (α := ℝ) (sliceBool X false).card, h2eq]
    obtain ⟨Y, hYX, hY_ge, hY_notJ⟩ := h𝒳_nonJ X hX𝒳 hX_large
    let W := sliceBool Y false ∩ sliceBool Y true
    -- Show ℐ_minus[W] ⊆ π(ℋ[Y])
    have hW_sub : inducedHypergraph ℐ_minus W ⊆ imageHypergraph Prod.fst (inducedHypergraph ℋ Y) := by
      intro L hL
      rcases Finset.mem_filter.mp hL with ⟨hLℐ, hLW⟩
      refine Finset.mem_image.mpr ⟨edgeOf L, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hLℐ, ?_⟩,
        (hedgeOf_props L hLℐ).2.1⟩
      intro x hx
      have hxfst : x.1 ∈ W := by
        apply hLW
        rw [← (hedgeOf_props L hLℐ).2.1]
        exact Finset.mem_image_of_mem Prod.fst hx
      rcases Finset.mem_inter.mp hxfst with ⟨hx0, hx1⟩
      rcases x with ⟨u, b⟩
      cases b
      · exact (Finset.mem_filter.mp hx0).2
      · exact (Finset.mem_filter.mp hx1).2
    -- Hence W cannot have |W| ≥ m / (8 r)
    have hW_lt : (W.card : ℝ) < (m : ℝ) / (8 * (r : ℝ)) := by
      by_contra hge
      push Not at hge
      exact hY_notJ (isJanson_of_subset hW_sub (hFminusJ W hge))
    -- |Y| = |Y^{(0)} ∪ Y^{(1)}| + |Y^{(0)} ∩ Y^{(1)}| < m + m / (8 r)
    have hY_lt : (Y.card : ℝ) < (m : ℝ) + (m : ℝ) / (8 * (r : ℝ)) := by
      have hcu := Finset.card_union_add_card_inter (sliceBool Y false) (sliceBool Y true)
      have hule : (sliceBool Y false ∪ sliceBool Y true).card ≤ m := Finset.card_le_univ _
      have hYeq : Y.card = (sliceBool Y false ∪ sliceBool Y true).card + W.card := by
        rw [card_eq_card_sliceBool, ← hcu]
      have hYeqR : (Y.card : ℝ) = ((sliceBool Y false ∪ sliceBool Y true).card : ℝ) + (W.card : ℝ) := by
        exact_mod_cast hYeq
      have huleR : ((sliceBool Y false ∪ sliceBool Y true).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hule
      linarith
    -- Combine with |Y| ≥ |X^{(0)}| + |X^{(1)}| - m / (128 r)
    have hX_split : (X.card : ℝ) = ((sliceBool X false).card : ℝ) + ((sliceBool X true).card : ℝ) := by
      exact_mod_cast card_eq_card_sliceBool X
    rw [hcardVR, hX_split] at hY_ge
    have hsimp : 2 * (m : ℝ) / (256 * (r : ℝ)) = (m : ℝ) / (128 * (r : ℝ)) := by ring
    rw [hsimp] at hY_ge
    have hbound : ((sliceBool X false).card : ℝ) < (m : ℝ) - (m : ℝ) / (16 * (r : ℝ)) := by
      have hfr : (m : ℝ) / (8 * (r : ℝ)) + (m : ℝ) / (128 * (r : ℝ)) + (m : ℝ) / (16 * (r : ℝ)) ≤
          (m : ℝ) / (4 * (r : ℝ)) := by
        rw [show (m : ℝ) / (8 * (r : ℝ)) + (m : ℝ) / (128 * (r : ℝ)) + (m : ℝ) / (16 * (r : ℝ)) =
            (25 / 128 : ℝ) * ((m : ℝ) / (r : ℝ)) by ring,
          show (m : ℝ) / (4 * (r : ℝ)) = (32 / 128 : ℝ) * ((m : ℝ) / (r : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith
    linarith [show (1 - 1 / (16 * (r : ℝ))) * (m : ℝ) = (m : ℝ) - (m : ℝ) / (16 * (r : ℝ)) by ring]
  -- Step 5: Union bound over 𝒳'
  have hbad_le : (bad.card : ℝ) ≤
      (𝒳'.card : ℝ) * ((2 : ℝ) ^ m * Real.exp (-(m : ℝ) * Real.log 2 / (16 * (r : ℝ)))) := by
    have hnat : bad.card ≤ ∑ X ∈ 𝒳', 2 ^ (sliceBool X false).card := by
      calc
        bad.card ≤ (𝒳'.biUnion fun X =>
            Finset.univ.filter fun B : Finset U => Finset.univ \ B ⊆ sliceBool X false).card :=
          Finset.card_le_card hbad_cover
        _ ≤ ∑ X ∈ 𝒳', (Finset.univ.filter fun B : Finset U => Finset.univ \ B ⊆ sliceBool X false).card :=
          Finset.card_biUnion_le
        _ = ∑ X ∈ 𝒳', 2 ^ (sliceBool X false).card := by
          refine Finset.sum_congr rfl fun X _ => card_nbhds_avoiding (sliceBool X false)
    have hreal : (bad.card : ℝ) ≤ ∑ X ∈ 𝒳', (2 : ℝ) ^ (sliceBool X false).card := by
      exact_mod_cast hnat
    have hterm_le : ∀ X ∈ 𝒳',
        (2 : ℝ) ^ (sliceBool X false).card ≤
          (2 : ℝ) ^ m * Real.exp (-(m : ℝ) * Real.log 2 / (16 * (r : ℝ))) := by
      intro X hX
      have h2m : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have h2X0 : (2 : ℝ) ^ (sliceBool X false).card =
          Real.exp (((sliceBool X false).card : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h2X0, h2m, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have h1 := mul_le_mul_of_nonneg_right (hX0_ub X hX) hlog2_pos
      linarith [show (1 - 1 / (16 * (r : ℝ))) * (m : ℝ) * Real.log 2 =
        (m : ℝ) * Real.log 2 + -(m : ℝ) * Real.log 2 / (16 * (r : ℝ)) by ring]
    calc
      (bad.card : ℝ) ≤ ∑ X ∈ 𝒳', (2 : ℝ) ^ (sliceBool X false).card := hreal
      _ ≤ ∑ _X ∈ 𝒳', ((2 : ℝ) ^ m * Real.exp (-(m : ℝ) * Real.log 2 / (16 * (r : ℝ)))) :=
            Finset.sum_le_sum hterm_le
      _ = (𝒳'.card : ℝ) * ((2 : ℝ) ^ m * Real.exp (-(m : ℝ) * Real.log 2 / (16 * (r : ℝ)))) := by
            simp [nsmul_eq_mul]
  have h𝒳'_le : (𝒳'.card : ℝ) ≤ Real.exp (3 * q * (2 * (m : ℝ)) * Real.log (4 / q)) := by
    have h1 : (𝒳'.card : ℝ) ≤ (𝒳.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    rw [hcardVR] at h𝒳_card
    exact le_trans h1 h𝒳_card
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_iff₀ h2m_pos]
  calc
    (bad.card : ℝ)
        ≤ (𝒳'.card : ℝ) * ((2 : ℝ) ^ m * Real.exp (-(m : ℝ) * Real.log 2 / (16 * (r : ℝ)))) := hbad_le
    _ ≤ Real.exp (3 * q * (2 * (m : ℝ)) * Real.log (4 / q)) *
          ((2 : ℝ) ^ m * Real.exp (-(m : ℝ) * Real.log 2 / (16 * (r : ℝ)))) :=
        mul_le_mul_of_nonneg_right h𝒳'_le (by positivity)
    _ = Real.exp (3 * q * (2 * (m : ℝ)) * Real.log (4 / q) -
          (m : ℝ) * Real.log 2 / (16 * (r : ℝ))) * (2 : ℝ) ^ m := by
        rw [show 3 * q * (2 * (m : ℝ)) * Real.log (4 / q) - (m : ℝ) * Real.log 2 / (16 * (r : ℝ)) =
          3 * q * (2 * (m : ℝ)) * Real.log (4 / q) + (-(m : ℝ) * Real.log 2 / (16 * (r : ℝ))) by ring,
          Real.exp_add]
        ring
    _ ≤ Real.exp (-(m : ℝ) * Real.log 2 / (32 * (r : ℝ))) * (2 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (extension_exponent_le hr rfl)) h2m_pos.le

end InducedRamsey
