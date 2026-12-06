import InducedRamsey.Defs
import InducedRamsey.ContainersCover

/-!
# Hardcore Container Theorem (Appendix A, `stmt:containersHardcovers`)

This file gives a 100% self-contained formalization of Theorem `stmt:containersHardcovers`
(Appendix A of Aragão–Campos–Dahia–Filipe–Marciano, `arXiv:2509.22629`, modified Theorem E
of Campos–Samotij `arXiv:2408.06617`).

All probabilities over the `q`-random subset `V_q` are defined combinatorially via finite
binomial weights `q^|A| (1-q)^{|V|-|A|}` (no `MeasureTheory` needed).
-/

open scoped BigOperators
open Finset

namespace InducedRamsey

variable {V : Type*}

/-! ### 1. Non-Strict Link and Finite `q`-Random Subset Probabilities -/

/-- Non-strict link `∂̲_Y 𝒢 = {E \ Y : E ∈ 𝒢}`. -/
def nonStrictLink [DecidableEq V] (𝒢 : Finset (Finset V)) (Y : Finset V) : Finset (Finset V) :=
  𝒢.image (· \ Y)

/-- Binomial probability weight of a subset `A ⊆ S` inside a ground set `S`. -/
def binomWeightOn (S : Finset V) (q : ℝ) (A : Finset V) : ℝ :=
  q ^ A.card * (1 - q) ^ (S.card - A.card)

/-- Binomial probability weight of `A ⊆ V` under `V_q`. -/
def binomWeight [Fintype V] (q : ℝ) (A : Finset V) : ℝ :=
  q ^ A.card * (1 - q) ^ (Fintype.card V - A.card)

open Classical in
/-- Probability `ℙ(P(V_q))` for a predicate `P` on `Finset V`. -/
noncomputable def probBinom [Fintype V] (q : ℝ) (P : Finset V → Prop) : ℝ :=
  ∑ A ∈ Finset.univ.filter P, binomWeight q A

lemma probBinom_eq_sum_filter [Fintype V] (q : ℝ) (P : Finset V → Prop) [DecidablePred P] :
    probBinom q P = ∑ A ∈ Finset.univ.filter P, binomWeight q A := by
  unfold probBinom
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext A; simp

/-- Conditional probability `ℙ(P(V_q) | Q(V_q))`. -/
noncomputable def condProbBinom [Fintype V] (q : ℝ) (P Q : Finset V → Prop) : ℝ :=
  probBinom q (fun A => P A ∧ Q A) / probBinom q Q

lemma binomWeight_nonneg [Fintype V] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (A : Finset V) :
    0 ≤ binomWeight q A :=
  mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (sub_nonneg.mpr hq1) _)

lemma binomWeight_pos [Fintype V] {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (A : Finset V) :
    0 < binomWeight q A :=
  mul_pos (pow_pos hq0 _) (pow_pos (sub_pos.mpr hq1) _)

lemma probBinom_nonneg [Fintype V] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (P : Finset V → Prop) :
    0 ≤ probBinom q P := by
  classical
  rw [probBinom_eq_sum_filter]
  exact Finset.sum_nonneg fun A _ => binomWeight_nonneg hq0 hq1 A

lemma sum_binomWeightOn_powerset [DecidableEq V] (S : Finset V) (q : ℝ) :
    ∑ A ∈ S.powerset, binomWeightOn S q A = 1 := by
  induction S using Finset.cons_induction with
  | empty => simp [binomWeightOn]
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
          intro x hx
          have hx' := hA (Finset.mem_of_mem_erase hx)
          rcases Finset.mem_cons.mp hx' with rfl | hxs
          · exact absurd rfl (Finset.ne_of_mem_erase hx)
          · exact hxs
        · left
          intro x hx
          rcases Finset.mem_cons.mp (hA hx) with rfl | hxs
          · exact absurd hx haA
          · exact hxs
      · rintro (hAs | ⟨B, hBs, rfl⟩)
        · exact hAs.trans (Finset.subset_cons ha)
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxB
          · exact Finset.mem_cons_self x s
          · exact Finset.mem_cons_of_mem (hBs hxB)
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro A hAs hAim
      rcases Finset.mem_image.mp hAim with ⟨B, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hAs (Finset.mem_insert_self a B))
    rw [hpart, Finset.sum_union hdisj]
    have h1 : ∑ A ∈ s.powerset, binomWeightOn (Finset.cons a s ha) q A =
        (1 - q) * ∑ A ∈ s.powerset, binomWeightOn s q A := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      have hle : A.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
      unfold binomWeightOn
      rw [Finset.card_cons, Nat.succ_sub hle, pow_succ]
      ring
    have h2 : ∑ A ∈ s.powerset.image (insert a), binomWeightOn (Finset.cons a s ha) q A =
        q * ∑ A ∈ s.powerset, binomWeightOn s q A := by
      rw [Finset.sum_image, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun B hB => ?_
        have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
        unfold binomWeightOn
        rw [Finset.card_cons, Finset.card_insert_of_notMem haB, Nat.succ_sub_succ]
        rw [pow_succ]
        ring
      · intro B₁ hB₁ B₂ hB₂ hEq
        have ha1 : a ∉ B₁ := fun h => ha (Finset.mem_powerset.mp hB₁ h)
        have ha2 : a ∉ B₂ := fun h => ha (Finset.mem_powerset.mp hB₂ h)
        have := congrArg (fun X => X.erase a) hEq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    rw [h1, h2, ih]
    ring

/-- Master product factorization of `probBinom` across a partition `T` and `V \ T`. -/
lemma probBinom_split [Fintype V] [DecidableEq V] (q : ℝ) (T : Finset V)
    (P₁ P₂ : Finset V → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    probBinom q (fun A => P₁ (A ∩ T) ∧ P₂ (A \ T)) =
      (∑ B ∈ T.powerset.filter P₁, binomWeightOn T q B) *
      (∑ C ∈ (Finset.univ \ T).powerset.filter P₂, binomWeightOn (Finset.univ \ T) q C) := by
  rw [probBinom_eq_sum_filter, Finset.sum_mul_sum, ← Finset.sum_product']
  let f : Finset V × Finset V → Finset V := fun p => p.1 ∪ p.2
  have hbij : Finset.univ.filter (fun A : Finset V => P₁ (A ∩ T) ∧ P₂ (A \ T)) =
      ((T.powerset.filter P₁) ×ˢ ((Finset.univ \ T).powerset.filter P₂)).image f := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product,
      Finset.mem_powerset, f]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(A ∩ T, A \ T), ⟨⟨Finset.inter_subset_right, h1⟩, ⟨?_, h2⟩⟩, ?_⟩
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
      · ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    · rintro ⟨⟨B, C⟩, ⟨⟨hBT, hP1⟩, ⟨hCT, hP2⟩⟩, rfl⟩
      have hdisj : Disjoint B C := by
        rw [Finset.disjoint_left]
        intro x hxB hxC
        exact (Finset.mem_sdiff.mp (hCT hxC)).2 (hBT hxB)
      have hinter : (B ∪ C) ∩ T = B := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxB | hxC, hxT⟩
          · exact hxB
          · exact absurd hxT (Finset.mem_sdiff.mp (hCT hxC)).2
        · intro hxB; exact ⟨Or.inl hxB, hBT hxB⟩
      have hsdiff : (B ∪ C) \ T = C := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxB | hxC, hxnotT⟩
          · exact absurd (hBT hxB) hxnotT
          · exact hxC
        · intro hxC; exact ⟨Or.inr hxC, (Finset.mem_sdiff.mp (hCT hxC)).2⟩
      rw [hinter, hsdiff]
      exact ⟨hP1, hP2⟩
  rw [hbij, Finset.sum_image]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hBT : p.1 ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hp1).1
    have hCT : p.2 ⊆ Finset.univ \ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hp2).1
    have hdisj : Disjoint p.1 p.2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (hCT hx2)).2 (hBT hx1)
    have hcard_u : (p.1 ∪ p.2).card = p.1.card + p.2.card :=
      Finset.card_union_of_disjoint hdisj
    have hcard_V : Fintype.card V = T.card + (Finset.univ \ T).card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ]
    have hle1 : p.1.card ≤ T.card := Finset.card_le_card hBT
    have hle2 : p.2.card ≤ (Finset.univ \ T).card := Finset.card_le_card hCT
    have hsub : Fintype.card V - (p.1 ∪ p.2).card =
        (T.card - p.1.card) + ((Finset.univ \ T).card - p.2.card) := by
      omega
    dsimp [f, binomWeight, binomWeightOn]
    rw [hsub, hcard_u, pow_add, pow_add]
    ring
  · intro p₁ hp₁ p₂ hp₂ hEq
    rcases Finset.mem_product.mp hp₁ with ⟨hp1a, hp1b⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hp2a, hp2b⟩
    have hB1 : p₁.1 ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hp1a).1
    have hC1 : p₁.2 ⊆ Finset.univ \ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hp1b).1
    have hB2 : p₂.1 ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hp2a).1
    have hC2 : p₂.2 ⊆ Finset.univ \ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hp2b).1
    dsimp [f] at hEq
    have h1 : p₁.1 = p₂.1 := by
      have hi1 : (p₁.1 ∪ p₁.2) ∩ T = p₁.1 := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hx, hxT⟩ => hx.elim id (fun hc => absurd hxT (Finset.mem_sdiff.mp (hC1 hc)).2),
          fun hx => ⟨Or.inl hx, hB1 hx⟩⟩
      have hi2 : (p₂.1 ∪ p₂.2) ∩ T = p₂.1 := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hx, hxT⟩ => hx.elim id (fun hc => absurd hxT (Finset.mem_sdiff.mp (hC2 hc)).2),
          fun hx => ⟨Or.inl hx, hB2 hx⟩⟩
      rw [← hi1, hEq, hi2]
    have h2 : p₁.2 = p₂.2 := by
      have hs1 : (p₁.1 ∪ p₁.2) \ T = p₁.2 := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨hx, hxT⟩ => hx.elim (fun hb => absurd (hB1 hb) hxT) id,
          fun hx => ⟨Or.inr hx, (Finset.mem_sdiff.mp (hC1 hx)).2⟩⟩
      have hs2 : (p₂.1 ∪ p₂.2) \ T = p₂.2 := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨hx, hxT⟩ => hx.elim (fun hb => absurd (hB2 hb) hxT) id,
          fun hx => ⟨Or.inr hx, (Finset.mem_sdiff.mp (hC2 hx)).2⟩⟩
      rw [← hs1, hEq, hs2]
    exact Prod.ext h1 h2

lemma sum_binomWeightOn_subset_eq [DecidableEq V] (T K : Finset V) (hKT : K ⊆ T) (q : ℝ) :
    ∑ B ∈ T.powerset.filter (K ⊆ ·), binomWeightOn T q B = q ^ K.card := by
  have hbij : T.powerset.filter (K ⊆ ·) = (T \ K).powerset.image (· ∪ K) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hBT, hKB⟩
      exact ⟨B \ K, Finset.sdiff_subset_sdiff hBT Subset.rfl, Finset.sdiff_union_of_subset hKB⟩
    · rintro ⟨D, hD, rfl⟩
      exact ⟨Finset.union_subset (hD.trans Finset.sdiff_subset) hKT, Finset.subset_union_right⟩
  rw [hbij, Finset.sum_image]
  · trans q ^ K.card * ∑ D ∈ (T \ K).powerset, binomWeightOn (T \ K) q D
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun D hD => ?_
      have hDsub : D ⊆ T \ K := Finset.mem_powerset.mp hD
      have hdisj : Disjoint D K := Finset.disjoint_of_subset_left hDsub Finset.sdiff_disjoint
      have hcu : (D ∪ K).card = D.card + K.card := Finset.card_union_of_disjoint hdisj
      have hcs : (T \ K).card = T.card - K.card := Finset.card_sdiff_of_subset hKT
      have hle : D.card ≤ (T \ K).card := Finset.card_le_card hDsub
      have hsub : T.card - (D ∪ K).card = (T \ K).card - D.card := by omega
      unfold binomWeightOn
      rw [hsub, hcu, pow_add]
      ring
    · rw [sum_binomWeightOn_powerset, mul_one]
  · intro D₁ hD₁ D₂ hD₂ hEq
    have hdisj1 : Disjoint D₁ K :=
      Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hD₁) Finset.sdiff_disjoint
    have hdisj2 : Disjoint D₂ K :=
      Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hD₂) Finset.sdiff_disjoint
    have := congrArg (· \ K) hEq
    simpa [Finset.union_sdiff_cancel_right hdisj1, Finset.union_sdiff_cancel_right hdisj2] using this

lemma probBinom_univ [Fintype V] [DecidableEq V] (q : ℝ) :
    probBinom (V := V) q (fun _ => True) = 1 := by
  have h := probBinom_split (V := V) q Finset.univ (fun _ => True) (fun _ => True)
  have h1 : (fun A : Finset V => True ∧ True) = (fun _ => True) := by ext; simp
  rw [h1] at h
  rw [h]
  have hpow1 : (Finset.univ : Finset V).powerset.filter (fun _ => True) =
      (Finset.univ : Finset V).powerset := by ext; simp
  have hpow2 : (Finset.univ \ (Finset.univ : Finset V)).powerset.filter (fun _ => True) =
      (Finset.univ \ (Finset.univ : Finset V)).powerset := by ext; simp
  rw [hpow1, hpow2, sum_binomWeightOn_powerset, sum_binomWeightOn_powerset, mul_one]

lemma probBinom_le_one [Fintype V] [DecidableEq V] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : Finset V → Prop) :
    probBinom q P ≤ 1 := by
  classical
  rw [← probBinom_univ (V := V) q, probBinom_eq_sum_filter, probBinom_eq_sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (by intro A _; simp) (fun A _ _ => binomWeight_nonneg hq0 hq1 A)

lemma isIndepSet_nonStrictLink_iff [DecidableEq V] (𝒢 : Finset (Finset V)) (T A : Finset V) :
    IsIndepSet (nonStrictLink 𝒢 T) A ↔ IsIndepSet (nonStrictLink 𝒢 T) (A \ T) := by
  constructor
  · intro hA E hE hEs
    exact hA E hE (hEs.trans Finset.sdiff_subset)
  · intro hAs E hE hEA
    rcases Finset.mem_image.mp hE with ⟨G, hG, rfl⟩
    apply hAs (G \ T) hE
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hEA hx, (Finset.mem_sdiff.mp hx).2⟩

lemma indep_and_subset_iff [DecidableEq V] (𝒢 : Finset (Finset V)) (T A : Finset V) :
    (T ⊆ A ∧ IsIndepSet 𝒢 A) ↔ (A ∩ T = T ∧ IsIndepSet (nonStrictLink 𝒢 T) (A \ T)) := by
  constructor
  · rintro ⟨hTA, hInd⟩
    refine ⟨Finset.inter_eq_right.mpr hTA, ?_⟩
    intro E hE hEAs
    rcases Finset.mem_image.mp hE with ⟨G, hG, rfl⟩
    apply hInd G hG
    intro x hxG
    by_cases hxT : x ∈ T
    · exact hTA hxT
    · exact (Finset.mem_sdiff.mp (hEAs (Finset.mem_sdiff.mpr ⟨hxG, hxT⟩))).1
  · rintro ⟨hinter, hInd⟩
    have hTA : T ⊆ A := Finset.inter_eq_right.mp hinter
    refine ⟨hTA, ?_⟩
    intro G hG hGA
    apply hInd (G \ T) (Finset.mem_image_of_mem _ hG)
    exact Finset.sdiff_subset_sdiff hGA Subset.rfl

/-! ### 2. Concavity Inequality `(1 - q)^(n - k) ≤ (1 - α)^k → k ≤ q n / α` -/

lemma card_le_of_binom_le {q α : ℝ} {n k : ℕ}
    (hq0 : 0 < q) (hqa : q ≤ α) (ha1 : α < 1)
    (hle : (1 - q) ^ (n - k) ≤ (1 - α) ^ k) :
    (k : ℝ) ≤ q * (n : ℝ) / α := by
  have h1q : 0 < 1 - q := by linarith
  have h1a : 0 < 1 - α := by linarith
  have ha0 : 0 < α := lt_of_lt_of_le hq0 hqa
  -- Step 1: Take logs: (n - k) * log(1 - q) ≤ k * log(1 - α)
  have hlog_le : ((n - k : ℕ) : ℝ) * Real.log (1 - q) ≤ (k : ℝ) * Real.log (1 - α) := by
    have h := Real.log_le_log (pow_pos h1q _) hle
    simpa [Real.log_pow] using h
  -- Note -log(1 - q) > 0 and -log(1 - α) > 0
  have hbq : 0 < -Real.log (1 - q) := by
    have : Real.log (1 - q) < 0 := Real.log_neg h1q (by linarith)
    linarith
  have hba : 0 < -Real.log (1 - α) := by
    have : Real.log (1 - α) < 0 := Real.log_neg h1a (by linarith)
    linarith
  -- Step 2: Convexity of exp: exp((q/α) * log(1 - α)) ≤ (1 - q/α) * 1 + (q/α) * (1 - α) = 1 - q
  have hconc : (q / α) * Real.log (1 - α) ≤ Real.log (1 - q) := by
    let t := q / α
    have ht0 : 0 ≤ t := div_nonneg hq0.le ha0.le
    have ht1 : t ≤ 1 := (div_le_one ha0).mpr hqa
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log (1 - α)))
      (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_log h1a] at hconv
    have hcomb : (1 - t) + t * (1 - α) = 1 - q := by
      dsimp [t]; field_simp; ring
    rw [hcomb] at hconv
    have hlog := Real.log_le_log (Real.exp_pos _) hconv
    rwa [Real.log_exp] at hlog
  have hcross : α * (-Real.log (1 - q)) ≤ q * (-Real.log (1 - α)) := by
    have hmul := mul_le_mul_of_nonneg_left hconc ha0.le
    rw [show α * (q / α * Real.log (1 - α)) = q * Real.log (1 - α) by field_simp] at hmul
    linarith
  -- Step 3: k * (-log(1 - α)) ≤ (n - k) * (-log(1 - q)) ≤ n * (-log(1 - q))
  have hnk_le : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
  have hk_bound : (k : ℝ) * (-Real.log (1 - α)) ≤ (n : ℝ) * (-Real.log (1 - q)) := by
    calc
      (k : ℝ) * (-Real.log (1 - α)) ≤ ((n - k : ℕ) : ℝ) * (-Real.log (1 - q)) := by linarith
      _ ≤ (n : ℝ) * (-Real.log (1 - q)) := mul_le_mul_of_nonneg_right hnk_le hbq.le
  -- Combine: α * k * (-log(1-α)) ≤ α * n * (-log(1-q)) ≤ q * n * (-log(1-α))
  have hfinal : α * (k : ℝ) * (-Real.log (1 - α)) ≤ q * (n : ℝ) * (-Real.log (1 - α)) := by
    calc
      α * (k : ℝ) * (-Real.log (1 - α)) = α * ((k : ℝ) * (-Real.log (1 - α))) := by ring
      _ ≤ α * ((n : ℝ) * (-Real.log (1 - q))) := mul_le_mul_of_nonneg_left hk_bound ha0.le
      _ = (n : ℝ) * (α * (-Real.log (1 - q))) := by ring
      _ ≤ (n : ℝ) * (q * (-Real.log (1 - α))) :=
            mul_le_mul_of_nonneg_left hcross (Nat.cast_nonneg n)
      _ = q * (n : ℝ) * (-Real.log (1 - α)) := by ring
  have hak : α * (k : ℝ) ≤ q * (n : ℝ) := le_of_mul_le_mul_right hfinal hba
  rwa [le_div_iff₀ ha0, mul_comm]

/-! ### 3. Main Theorem of Appendix A (`stmt:containersHardcovers`) -/

/-- Helper for Appendix A: given `T ∈ I(𝒢)` satisfying the fingerprint bound and nonempty `L`
satisfying the conditional bound on `∂̲_T 𝒢`, we have `L ⊄ T` and `L ∪ T` also satisfies the
fingerprint bound. -/
lemma hardcore_extend_good [Fintype V] [DecidableEq V] (𝒢 : Finset (Finset V)) {α q : ℝ}
    (hq0 : 0 < q) (hqa : q ≤ α) (ha1 : α < 1)
    {T L : Finset V} (hT_ind : IsIndepSet 𝒢 T) (hLne : L.Nonempty)
    (hGoodT : condProbBinom q (fun A => T ⊆ A) (IsIndepSet 𝒢) ≤ (1 - α) ^ T.card * q ^ T.card)
    (hL_bound : condProbBinom q (fun A => L ⊆ A) (IsIndepSet (nonStrictLink 𝒢 T)) ≤
      (1 - α) ^ L.card * q ^ L.card) :
    ¬ L ⊆ T ∧
    condProbBinom q (fun A => L ∪ T ⊆ A) (IsIndepSet 𝒢) ≤
      (1 - α) ^ (L ∪ T).card * q ^ (L ∪ T).card := by
  classical
  have hq1 : q < 1 := lt_of_le_of_lt hqa ha1
  have ha0 : 0 < α := lt_of_lt_of_le hq0 hqa
  have hden_G_pos : 0 < probBinom q (IsIndepSet 𝒢) := by
    rw [probBinom_eq_sum_filter]
    have hmem : T ∈ Finset.univ.filter (IsIndepSet 𝒢) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT_ind⟩
    exact lt_of_lt_of_le (binomWeight_pos hq0 hq1 T)
      (Finset.single_le_sum (fun A _ => binomWeight_nonneg hq0.le hq1.le A) hmem)
  have hemp_ind : IsIndepSet (nonStrictLink 𝒢 T) ∅ := by
    intro E hE hE0
    rcases Finset.mem_image.mp hE with ⟨G, hG, rfl⟩
    exact hT_ind G hG (Finset.sdiff_eq_empty_iff_subset.mp (Finset.subset_empty.mp hE0))
  have hden_link_pos : 0 < probBinom q (IsIndepSet (nonStrictLink 𝒢 T)) := by
    rw [probBinom_eq_sum_filter]
    have hmem : (∅ : Finset V) ∈ Finset.univ.filter (IsIndepSet (nonStrictLink 𝒢 T)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hemp_ind⟩
    exact lt_of_lt_of_le (binomWeight_pos hq0 hq1 ∅)
      (Finset.single_le_sum (fun A _ => binomWeight_nonneg hq0.le hq1.le A) hmem)
  let Z_link : ℝ :=
    ∑ C ∈ (Finset.univ \ T).powerset.filter (IsIndepSet (nonStrictLink 𝒢 T)),
      binomWeightOn (Finset.univ \ T) q C
  let Z_L : ℝ :=
    ∑ C ∈ (Finset.univ \ T).powerset.filter
        (fun C => L \ T ⊆ C ∧ IsIndepSet (nonStrictLink 𝒢 T) C),
      binomWeightOn (Finset.univ \ T) q C
  have hprob_link_eq : probBinom q (IsIndepSet (nonStrictLink 𝒢 T)) = Z_link := by
    have h1 : probBinom q (IsIndepSet (nonStrictLink 𝒢 T)) =
        probBinom q (fun A => True ∧ IsIndepSet (nonStrictLink 𝒢 T) (A \ T)) := by
      rw [probBinom_eq_sum_filter, probBinom_eq_sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext A; simp [isIndepSet_nonStrictLink_iff]
    rw [h1, probBinom_split q T (fun _ => True) (IsIndepSet (nonStrictLink 𝒢 T))]
    have hT1 : ∑ B ∈ T.powerset.filter (fun _ => True), binomWeightOn T q B = 1 := by
      have hfilt : T.powerset.filter (fun _ => True) = T.powerset := by ext; simp
      rw [hfilt, sum_binomWeightOn_powerset]
    rw [hT1, one_mul]
  have hZ_pos : 0 < Z_link := hprob_link_eq ▸ hden_link_pos
  have hprob_L_link : probBinom q (fun A => L ⊆ A ∧ IsIndepSet (nonStrictLink 𝒢 T) A) =
      q ^ (L ∩ T).card * Z_L := by
    have h1 : probBinom q (fun A => L ⊆ A ∧ IsIndepSet (nonStrictLink 𝒢 T) A) =
        probBinom q (fun A => (L ∩ T ⊆ A ∩ T) ∧
          (L \ T ⊆ A \ T ∧ IsIndepSet (nonStrictLink 𝒢 T) (A \ T))) := by
      rw [probBinom_eq_sum_filter, probBinom_eq_sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [isIndepSet_nonStrictLink_iff (𝒢 := 𝒢) (T := T) (A := A)]
      constructor
      · rintro ⟨hLA, hInd⟩
        exact ⟨Finset.inter_subset_inter_right hLA, Finset.sdiff_subset_sdiff hLA Subset.rfl, hInd⟩
      · rintro ⟨h1, h2, hInd⟩
        refine ⟨?_, hInd⟩
        intro x hxL
        by_cases hxT : x ∈ T
        · exact (Finset.mem_inter.mp (h1 (Finset.mem_inter.mpr ⟨hxL, hxT⟩))).1
        · exact (Finset.mem_sdiff.mp (h2 (Finset.mem_sdiff.mpr ⟨hxL, hxT⟩))).1
    rw [h1, probBinom_split q T (fun B => L ∩ T ⊆ B)
      (fun C => L \ T ⊆ C ∧ IsIndepSet (nonStrictLink 𝒢 T) C),
      sum_binomWeightOn_subset_eq T (L ∩ T) Finset.inter_subset_right q]
  have hL_not_sub_T : ¬ L ⊆ T := by
    intro hLT
    have hLs : L \ T = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hLT
    have hZL_eq : Z_L = Z_link := by
      dsimp [Z_L, Z_link]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext C; simp [hLs]
    have hcond_eq : condProbBinom q (fun A => L ⊆ A) (IsIndepSet (nonStrictLink 𝒢 T)) =
        q ^ L.card := by
      unfold condProbBinom
      rw [hprob_L_link, hprob_link_eq, hZL_eq, Finset.inter_eq_left.mpr hLT,
        mul_div_cancel_right₀ _ hZ_pos.ne']
    rw [hcond_eq] at hL_bound
    have h1a_lt : (1 - α) ^ L.card < 1 :=
      pow_lt_one₀ (sub_nonneg.mpr ha1.le) (by linarith) (Finset.card_pos.mpr hLne).ne'
    have hqpow_pos : 0 < q ^ L.card := pow_pos hq0 _
    nlinarith
  have hprob_T : probBinom q (fun A => T ⊆ A ∧ IsIndepSet 𝒢 A) = q ^ T.card * Z_link := by
    have h1 : probBinom q (fun A => T ⊆ A ∧ IsIndepSet 𝒢 A) =
        probBinom q (fun A => A ∩ T = T ∧ IsIndepSet (nonStrictLink 𝒢 T) (A \ T)) := by
      rw [probBinom_eq_sum_filter, probBinom_eq_sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext A; simp [indep_and_subset_iff]
    rw [h1, probBinom_split q T (fun B => B = T) (IsIndepSet (nonStrictLink 𝒢 T))]
    have hfiltT : T.powerset.filter (fun B => B = T) = {T} := by
      ext B; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ Subset.rfl, h⟩⟩
    have hbwT : binomWeightOn T q T = q ^ T.card := by simp [binomWeightOn]
    rw [hfiltT, Finset.sum_singleton, hbwT]
  have hprob_LT : probBinom q (fun A => L ∪ T ⊆ A ∧ IsIndepSet 𝒢 A) = q ^ T.card * Z_L := by
    have h1 : probBinom q (fun A => L ∪ T ⊆ A ∧ IsIndepSet 𝒢 A) =
        probBinom q (fun A => A ∩ T = T ∧
          (L \ T ⊆ A \ T ∧ IsIndepSet (nonStrictLink 𝒢 T) (A \ T))) := by
      rw [probBinom_eq_sum_filter, probBinom_eq_sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hLTA, hInd⟩
        have hTA : T ⊆ A := Finset.subset_union_right.trans hLTA
        have hLA : L ⊆ A := Finset.subset_union_left.trans hLTA
        rcases (indep_and_subset_iff 𝒢 T A).mp ⟨hTA, hInd⟩ with ⟨hinter, hInd'⟩
        exact ⟨hinter, Finset.sdiff_subset_sdiff hLA Subset.rfl, hInd'⟩
      · rintro ⟨hinter, hLs, hInd'⟩
        rcases (indep_and_subset_iff 𝒢 T A).mpr ⟨hinter, hInd'⟩ with ⟨hTA, hInd⟩
        refine ⟨Finset.union_subset ?_ hTA, hInd⟩
        intro x hxL
        by_cases hxT : x ∈ T
        · exact hTA hxT
        · exact (Finset.mem_sdiff.mp (hLs (Finset.mem_sdiff.mpr ⟨hxL, hxT⟩))).1
    rw [h1, probBinom_split q T (fun B => B = T)
      (fun C => L \ T ⊆ C ∧ IsIndepSet (nonStrictLink 𝒢 T) C)]
    have hfiltT : T.powerset.filter (fun B => B = T) = {T} := by
      ext B; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ Subset.rfl, h⟩⟩
    have hbwT : binomWeightOn T q T = q ^ T.card := by simp [binomWeightOn]
    rw [hfiltT, Finset.sum_singleton, hbwT]
  refine ⟨hL_not_sub_T, ?_⟩
  have hcond_eq : condProbBinom q (fun A => L ∪ T ⊆ A) (IsIndepSet 𝒢) =
      condProbBinom q (fun A => L ⊆ A) (IsIndepSet (nonStrictLink 𝒢 T)) *
      condProbBinom q (fun A => T ⊆ A) (IsIndepSet 𝒢) / q ^ (L ∩ T).card := by
    unfold condProbBinom
    rw [hprob_LT, hprob_L_link, hprob_link_eq, hprob_T]
    have hqinter_ne : q ^ (L ∩ T).card ≠ 0 := (pow_pos hq0 _).ne'
    field_simp [hZ_pos.ne', hden_G_pos.ne', hqinter_ne]
  rw [hcond_eq]
  have hgood_T_nn : 0 ≤ condProbBinom q (fun A => T ⊆ A) (IsIndepSet 𝒢) :=
    div_nonneg (probBinom_nonneg hq0.le hq1.le _) hden_G_pos.le
  have hmul : condProbBinom q (fun A => L ⊆ A) (IsIndepSet (nonStrictLink 𝒢 T)) *
      condProbBinom q (fun A => T ⊆ A) (IsIndepSet 𝒢) ≤
      ((1 - α) ^ L.card * q ^ L.card) * ((1 - α) ^ T.card * q ^ T.card) :=
    mul_le_mul hL_bound hGoodT hgood_T_nn
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr ha1.le) _) (pow_nonneg hq0.le _))
  have hdiv : condProbBinom q (fun A => L ⊆ A) (IsIndepSet (nonStrictLink 𝒢 T)) *
      condProbBinom q (fun A => T ⊆ A) (IsIndepSet 𝒢) / q ^ (L ∩ T).card ≤
      ((1 - α) ^ L.card * q ^ L.card) * ((1 - α) ^ T.card * q ^ T.card) / q ^ (L ∩ T).card :=
    div_le_div_of_nonneg_right hmul (pow_nonneg hq0.le _)
  have hcard_u : (L ∪ T).card + (L ∩ T).card = L.card + T.card :=
    Finset.card_union_add_card_inter L T
  have hpow_q : q ^ L.card * q ^ T.card / q ^ (L ∩ T).card = q ^ (L ∪ T).card := by
    rw [← pow_add, ← hcard_u, pow_add, mul_div_cancel_right₀ _ (pow_pos hq0 _).ne']
  have hpow_a : (1 - α) ^ (L.card + T.card) ≤ (1 - α) ^ (L ∪ T).card :=
    pow_le_pow_of_le_one (sub_nonneg.mpr ha1.le) (by linarith) (by omega)
  have hrhs_eq : ((1 - α) ^ L.card * q ^ L.card) * ((1 - α) ^ T.card * q ^ T.card) /
      q ^ (L ∩ T).card = (1 - α) ^ (L.card + T.card) * q ^ (L ∪ T).card := by
    rw [← hpow_q, pow_add]; ring
  rw [hrhs_eq] at hdiv
  exact le_trans hdiv (mul_le_mul_of_nonneg_right hpow_a (pow_nonneg hq0.le _))

/-- **Appendix A (`stmt:containersHardcovers`)** of Aragão–Campos–Dahia–Filipe–Marciano
(self-contained modification of Campos–Samotij Theorem E). -/
theorem containers_hardcore [Fintype V] [DecidableEq V] (𝒢 : Finset (Finset V)) {α q : ℝ}
    (hq0 : 0 < q) (hqa : q ≤ α) (ha1 : α < 1) :
    ∃ (𝒯 : Finset (Finset V)) (φ : Finset V → Finset V)
      (𝒞 : Finset V → Finset (Finset V)),
      (∀ I : Finset V, IsIndepSet 𝒢 I → φ I ∈ 𝒯 ∧ φ I ⊆ I) ∧
      (∀ T ∈ 𝒯, (T.card : ℝ) ≤ q * (Fintype.card V : ℝ) / α) ∧
      (∀ T ∈ 𝒯,
        𝒢 ⊆ 𝒞 T ∧
        (∀ L : Finset V, L.Nonempty → L ∉ 𝒞 T →
          (1 - α) ^ L.card * q ^ L.card <
            condProbBinom q (fun A => L ⊆ A) (IsIndepSet (nonStrictLink 𝒢 T))) ∧
        (∀ I : Finset V, IsIndepSet 𝒢 I → φ I = T → IsIndepSet (𝒞 T) I)) := by
  classical
  have hq1 : q < 1 := lt_of_le_of_lt hqa ha1
  let Good (T : Finset V) : Prop :=
    condProbBinom q (fun A => T ⊆ A) (IsIndepSet 𝒢) ≤ (1 - α) ^ T.card * q ^ T.card
  have hGood_empty : ∀ I : Finset V, IsIndepSet 𝒢 I → Good ∅ := by
    intro I hI
    have hpos : 0 < probBinom q (IsIndepSet 𝒢) := by
      rw [probBinom_eq_sum_filter]
      have hI_mem : I ∈ Finset.univ.filter (IsIndepSet 𝒢) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩
      exact lt_of_lt_of_le (binomWeight_pos hq0 hq1 I)
        (Finset.single_le_sum (fun A _ => binomWeight_nonneg hq0.le hq1.le A) hI_mem)
    dsimp [Good, condProbBinom]
    have hEq : probBinom q (fun A => (∅ : Finset V) ⊆ A ∧ IsIndepSet 𝒢 A) =
        probBinom q (IsIndepSet 𝒢) := by
      rw [probBinom_eq_sum_filter, probBinom_eq_sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext A; simp
    rw [hEq, div_self hpos.ne']
    simp
  have hex_φ : ∃ φ : Finset V → Finset V, ∀ I : Finset V, IsIndepSet 𝒢 I →
      φ I ⊆ I ∧ Good (φ I) ∧ ∀ T' : Finset V, φ I ⊂ T' → T' ⊆ I → ¬ Good T' := by
    have hpt : ∀ I : Finset V, ∃ T : Finset V,
        IsIndepSet 𝒢 I → T ⊆ I ∧ Good T ∧ ∀ T' : Finset V, T ⊂ T' → T' ⊆ I → ¬ Good T' := by
      intro I
      by_cases hI : IsIndepSet 𝒢 I
      · let candI : Finset (Finset V) := I.powerset.filter Good
        have hne : candI.Nonempty :=
          ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset I), hGood_empty I hI⟩⟩
        let m := (candI.image Finset.card).max' (hne.image _)
        have hmem := Finset.max'_mem (candI.image Finset.card) (hne.image _)
        rcases Finset.mem_image.mp hmem with ⟨T, hT_cand, hcard⟩
        refine ⟨T, fun _ => ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hT_cand).1,
          (Finset.mem_filter.mp hT_cand).2, ?_⟩⟩
        intro T' hss hT'I hGood'
        have hT'_cand : T' ∈ candI := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT'I, hGood'⟩
        have hle : T'.card ≤ m :=
          Finset.le_max' (candI.image Finset.card) T'.card (Finset.mem_image_of_mem _ hT'_cand)
        have hlt := Finset.card_lt_card hss
        omega
      · exact ⟨∅, fun h => absurd h hI⟩
    exact ⟨fun I => Classical.choose (hpt I), fun I hI => Classical.choose_spec (hpt I) hI⟩
  obtain ⟨φ, hφ_spec⟩ := hex_φ
  let indeps : Finset (Finset V) := Finset.univ.filter (IsIndepSet 𝒢)
  let 𝒯 : Finset (Finset V) := indeps.image φ
  let 𝒞 : Finset V → Finset (Finset V) := fun T =>
    Finset.univ.filter fun L : Finset V =>
      L.Nonempty ∧
      condProbBinom q (fun A => L ⊆ A) (IsIndepSet (nonStrictLink 𝒢 T)) ≤
        (1 - α) ^ L.card * q ^ L.card
  refine ⟨𝒯, φ, 𝒞, ?_, ?_, ?_⟩
  · intro I hI
    exact ⟨Finset.mem_image_of_mem φ (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩),
      (hφ_spec I hI).1⟩
  · intro T hT
    rcases Finset.mem_image.mp hT with ⟨I, hI_mem, rfl⟩
    have hI : IsIndepSet 𝒢 I := (Finset.mem_filter.mp hI_mem).2
    obtain ⟨hTI, hGoodT, _⟩ := hφ_spec I hI
    have hT_ind : IsIndepSet 𝒢 (φ I) := fun E hE hET => hI E hE (hET.trans hTI)
    have hden_pos : 0 < probBinom q (IsIndepSet 𝒢) := by
      rw [probBinom_eq_sum_filter]
      have hmem : φ I ∈ Finset.univ.filter (IsIndepSet 𝒢) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT_ind⟩
      exact lt_of_lt_of_le (binomWeight_pos hq0 hq1 (φ I))
        (Finset.single_le_sum (fun A _ => binomWeight_nonneg hq0.le hq1.le A) hmem)
    have hden_le1 : probBinom q (IsIndepSet 𝒢) ≤ 1 := probBinom_le_one hq0.le hq1.le _
    have hlb : binomWeight q (φ I) ≤ probBinom q (fun A => φ I ⊆ A ∧ IsIndepSet 𝒢 A) := by
      rw [probBinom_eq_sum_filter]
      have hmem : φ I ∈ Finset.univ.filter (fun A => φ I ⊆ A ∧ IsIndepSet 𝒢 A) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subset.rfl, hT_ind⟩
      exact Finset.single_le_sum (fun A _ => binomWeight_nonneg hq0.le hq1.le A) hmem
    have hub : probBinom q (fun A => φ I ⊆ A ∧ IsIndepSet 𝒢 A) ≤
        condProbBinom q (fun A => φ I ⊆ A) (IsIndepSet 𝒢) := by
      unfold condProbBinom
      rw [le_div_iff₀ hden_pos]
      have hnn := probBinom_nonneg hq0.le hq1.le (fun A => φ I ⊆ A ∧ IsIndepSet 𝒢 A)
      nlinarith
    have hcomb : (1 - q) ^ (Fintype.card V - (φ I).card) * q ^ (φ I).card ≤
        (1 - α) ^ (φ I).card * q ^ (φ I).card := by
      have hbw : binomWeight q (φ I) =
          (1 - q) ^ (Fintype.card V - (φ I).card) * q ^ (φ I).card := by
        unfold binomWeight; ring
      linarith [hGoodT]
    have hpow_le : (1 - q) ^ (Fintype.card V - (φ I).card) ≤ (1 - α) ^ (φ I).card :=
      le_of_mul_le_mul_right hcomb (pow_pos hq0 _)
    exact card_le_of_binom_le hq0 hqa ha1 hpow_le
  · intro T hT
    rcases Finset.mem_image.mp hT with ⟨I₀, hI₀_mem, hEqT⟩
    have hI₀ : IsIndepSet 𝒢 I₀ := (Finset.mem_filter.mp hI₀_mem).2
    obtain ⟨hTI₀, hGoodT0, _⟩ := hφ_spec I₀ hI₀
    rw [hEqT] at hTI₀ hGoodT0
    have hT_ind : IsIndepSet 𝒢 T := fun E hE hET => hI₀ E hE (hET.trans hTI₀)
    refine ⟨?_, ?_, ?_⟩
    · intro E hE
      have hE_ne : E.Nonempty := by
        by_contra hemp
        have hE0 : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
        subst hE0
        exact hT_ind ∅ hE (Finset.empty_subset T)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ E, hE_ne, ?_⟩
      have hnum0 : probBinom q (fun A => E ⊆ A ∧ IsIndepSet (nonStrictLink 𝒢 T) A) = 0 := by
        rw [probBinom_eq_sum_filter]
        refine Finset.sum_eq_zero fun A hA => ?_
        exfalso
        rcases (Finset.mem_filter.mp hA).2 with ⟨hEA, hAind⟩
        exact hAind (E \ T) (Finset.mem_image_of_mem _ hE) (Finset.sdiff_subset.trans hEA)
      unfold condProbBinom
      rw [hnum0, zero_div]
      exact mul_nonneg (pow_nonneg (sub_nonneg.mpr ha1.le) _) (pow_nonneg hq0.le _)
    · intro L hLne hL
      have hnot : ¬ condProbBinom q (fun A => L ⊆ A) (IsIndepSet (nonStrictLink 𝒢 T)) ≤
          (1 - α) ^ L.card * q ^ L.card := fun hle =>
        hL (Finset.mem_filter.mpr ⟨Finset.mem_univ L, hLne, hle⟩)
      exact lt_of_not_ge hnot
    · intro I hI hφI L hL𝒞 hLI
      rcases (Finset.mem_filter.mp hL𝒞).2 with ⟨hLne, hL_bound⟩
      obtain ⟨hL_not_T, hGood_LT⟩ := hardcore_extend_good 𝒢 hq0 hqa ha1 hT_ind hLne hGoodT0 hL_bound
      have hss : T ⊂ L ∪ T := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right,
        fun hEq => hL_not_T (Finset.subset_union_left.trans hEq.symm.subset)⟩
      have hLTI : L ∪ T ⊆ I := Finset.union_subset hLI (hφI ▸ (hφ_spec I hI).1)
      exact (hφ_spec I hI).2.2 (L ∪ T) (hφI.symm ▸ hss) hLTI hGood_LT

end InducedRamsey
