/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.Comparison
public import MarketFirstBridge.Existence

/-!
# Relabeling workers and the fixed-matching sampling law

Relabeling workers preserves the independent exponential market law. It takes any fixed
perfect matching to the diagonal, preserving stability and total firm rank. Summing over
all perfect matchings gives the ratio-of-expectations formula for diagonal conditioning.
-/

@[expose] public section

namespace MarketFirstBridge

open MeasureTheory ProbabilityTheory SwitchingCostMatching
open scoped BigOperators

/-- The coordinate permutation that gives worker `j` the old label `M j`. -/
def workerCoordinateEquiv {n : ℕ} (M : PerfectMatching n) :
    (Bool × Fin n × Fin n) ≃ (Bool × Fin n × Fin n) :=
  (Equiv.refl Bool).prodCongr ((Equiv.refl (Fin n)).prodCongr M)

/-- Relabel workers simultaneously in both utility matrices. -/
def relabelWorkers {n : ℕ} (M : PerfectMatching n) (p : Profile n n) : Profile n n :=
  fun ij ↦ p (workerCoordinateEquiv M ij)

@[simp]
theorem relabelWorkers_apply {n : ℕ} (M : PerfectMatching n) (p : Profile n n)
    (b : Bool) (i j : Fin n) :
    relabelWorkers M p (b, i, j) = p (b, i, M j) := rfl

/-- Relabeling carries diagonal blocking pairs to blocking pairs of the fixed matching. -/
theorem isBlockingPair_relabelWorkers {n : ℕ} (M : PerfectMatching n) (p : Profile n n)
    (ε : ℝ) (i j : Fin n) :
    IsBlockingPair (relabelWorkers M p) ε (Equiv.refl (Fin n)).toEmbedding i j ↔
      IsBlockingPair p ε M.toEmbedding i (M j) := by
  simp [IsBlockingPair]

/-- Diagonal stability after relabeling is stability of the original fixed matching. -/
theorem isStable_relabelWorkers {n : ℕ} (M : PerfectMatching n) (p : Profile n n) (ε : ℝ) :
    SwitchingCostMatching.IsStable (relabelWorkers M p) ε (Equiv.refl (Fin n)).toEmbedding ↔
      SwitchingCostMatching.IsStable p ε M.toEmbedding := by
  constructor
  · intro h i j
    obtain ⟨k, rfl⟩ := M.surjective j
    exact (isBlockingPair_relabelWorkers M p ε i k).not.mp (h i k)
  · intro h i j
    exact (isBlockingPair_relabelWorkers M p ε i j).not.mpr (h i (M j))

/-- Relabeling preserves the firm's total rank statistic. -/
theorem firmRankSum_relabelWorkers {n : ℕ} (M : PerfectMatching n) (p : Profile n n) :
    firmRankSum (relabelWorkers M p) (Equiv.refl (Fin n)) = firmRankSum p M := by
  classical
  unfold firmRankSum
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j, if p (false, i, M i) ≤ p (false, i, M j) then (1 : ℕ) else 0) = _
  exact Equiv.sum_comp M
    (fun j ↦ if p (false, i, M i) ≤ p (false, i, j) then (1 : ℕ) else 0)

/-- The worker relabeling as a measurable equivalence of profile spaces. -/
def workerProfileEquiv {n : ℕ} (M : PerfectMatching n) : Profile n n ≃ᵐ Profile n n :=
  MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (workerCoordinateEquiv M).symm

@[simp]
theorem workerProfileEquiv_apply {n : ℕ} (M : PerfectMatching n) (p : Profile n n) :
    workerProfileEquiv M p = relabelWorkers M p := by
  funext ij
  simp [workerProfileEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, relabelWorkers]

/-- Relabeling preserves the ordinary independent exponential market law. -/
theorem measurePreserving_workerProfileEquiv {n : ℕ} (M : PerfectMatching n) :
    MeasurePreserving (workerProfileEquiv M)
      (profileMeasureWithWorkers n n) (profileMeasureWithWorkers n n) := by
  let := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  exact measurePreserving_piCongrLeft (fun _ ↦ expMeasure 1) (workerCoordinateEquiv M).symm

/-- Stability of a fixed perfect matching as an event in the ordinary market. -/
def fixedStableEvent {n : ℕ} (M : PerfectMatching n) (ε : ℝ) : Set (Profile n n) :=
  {p | SwitchingCostMatching.IsStable p ε M.toEmbedding}

/-- Joint stability and the firm-rank cutoff for a fixed perfect matching. -/
def fixedGoodEvent {n : ℕ} (M : PerfectMatching n) (ε t : ℝ) : Set (Profile n n) :=
  {p | SwitchingCostMatching.IsStable p ε M.toEmbedding ∧ (firmRankSum p M : ℝ) ≤ (n : ℝ) ^ (1 + t)}

/-- Stability has the same probability for every fixed matching. -/
theorem fixedStableEvent_probability_eq {n : ℕ} (M : PerfectMatching n) (ε : ℝ) :
    (profileMeasureWithWorkers n n).real (fixedStableEvent M ε) =
      (profileMeasureWithWorkers n n).real (fixedStableEvent (Equiv.refl (Fin n)) ε) := by
  classical
  have h := (measurePreserving_workerProfileEquiv M).integral_comp'
    ((fixedStableEvent (Equiv.refl (Fin n)) ε).indicator (fun _ ↦ (1 : ℝ)))
  have heq : (fun p ↦ (fixedStableEvent (Equiv.refl (Fin n)) ε).indicator
      (fun _ ↦ (1 : ℝ)) (workerProfileEquiv M p)) =
      (fixedStableEvent M ε).indicator (fun _ ↦ (1 : ℝ)) := by
    funext p
    rw [workerProfileEquiv_apply]
    change (if SwitchingCostMatching.IsStable (relabelWorkers M p) ε (Equiv.refl (Fin n)).toEmbedding then
      (1 : ℝ) else 0) = if SwitchingCostMatching.IsStable p ε M.toEmbedding then 1 else 0
    rw [isStable_relabelWorkers]
  have hm (N : PerfectMatching n) : MeasurableSet (fixedStableEvent N ε) :=
    measurableSet_isStable n ε N
  rw [heq, integral_indicator_const _ (hm M),
    integral_indicator_const _ (hm (Equiv.refl (Fin n)))] at h
  simpa using h

/-- Joint stability and the rank cutoff have the same probability for every fixed matching. -/
theorem fixedGoodEvent_probability_eq {n : ℕ} (M : PerfectMatching n) (ε t : ℝ) :
    (profileMeasureWithWorkers n n).real (fixedGoodEvent M ε t) =
      (profileMeasureWithWorkers n n).real (fixedGoodEvent (Equiv.refl (Fin n)) ε t) := by
  classical
  have h := (measurePreserving_workerProfileEquiv M).integral_comp'
    ((fixedGoodEvent (Equiv.refl (Fin n)) ε t).indicator (fun _ ↦ (1 : ℝ)))
  have heq : (fun p ↦ (fixedGoodEvent (Equiv.refl (Fin n)) ε t).indicator
      (fun _ ↦ (1 : ℝ)) (workerProfileEquiv M p)) =
      (fixedGoodEvent M ε t).indicator (fun _ ↦ (1 : ℝ)) := by
    funext p
    rw [workerProfileEquiv_apply]
    simp only [Set.indicator, fixedGoodEvent, Set.mem_ofPred_eq,
      isStable_relabelWorkers, firmRankSum_relabelWorkers]
    split_ifs with hh <;> simp [hh]
  have hm (N : PerfectMatching n) : MeasurableSet (fixedGoodEvent N ε t) :=
    (measurableSet_isStable n ε N).inter (measurableSet_rankCutoff n t N)
  rw [heq, integral_indicator_const _ (hm M),
    integral_indicator_const _ (hm (Equiv.refl (Fin n)))] at h
  simpa using h

open scoped Classical in
private theorem integral_card_filter {α Ω : Type*} [Fintype α] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s : α → Set Ω) (hs : ∀ a, MeasurableSet (s a)) :
    (∫ p, ((Finset.univ.filter fun a ↦ p ∈ s a).card : ℝ) ∂μ) =
      ∑ a, μ.real (s a) := by
  classical
  have heq (p : Ω) : ((Finset.univ.filter fun a ↦ p ∈ s a).card : ℝ) =
      ∑ a, (s a).indicator (fun _ ↦ (1 : ℝ)) p := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : p ∈ s a <;> simp [ha]
  simp_rw [heq]
  rw [integral_finsetSum _ fun a _ ↦ (integrable_const (1 : ℝ)).indicator (hs a)]
  simp [integral_indicator_const, hs]

/-- The expected stable count is the number of matchings times diagonal stability mass. -/
theorem expectedStableCount_eq (n : ℕ) (ε : ℝ) :
    expectedStableCount n ε = (Fintype.card (PerfectMatching n) : ℝ) *
      (profileMeasureWithWorkers n n).real (fixedStableEvent (Equiv.refl (Fin n)) ε) := by
  classical
  have h := integral_card_filter (profileMeasureWithWorkers n n)
    (fun M : PerfectMatching n ↦ fixedStableEvent M ε)
    (fun M ↦ measurableSet_isStable n ε M)
  change expectedStableCount n ε = _ at h
  rw [h]
  simp_rw [fixedStableEvent_probability_eq]
  simp

/-- The expected cutoff count is the number of matchings times diagonal joint mass. -/
theorem expectedGoodStableCount_eq (n : ℕ) (ε t : ℝ) :
    expectedGoodStableCount n ε t = (Fintype.card (PerfectMatching n) : ℝ) *
      (profileMeasureWithWorkers n n).real (fixedGoodEvent (Equiv.refl (Fin n)) ε t) := by
  classical
  have h := integral_card_filter (profileMeasureWithWorkers n n)
    (fun M : PerfectMatching n ↦ fixedGoodEvent M ε t)
    (fun M ↦ (measurableSet_isStable n ε M).inter (measurableSet_rankCutoff n t M))
  have heq (p : Profile n n) : goodStableCount p ε t =
      (Finset.univ.filter fun M : PerfectMatching n ↦ p ∈ fixedGoodEvent M ε t).card := by
    unfold goodStableCount goodStableMatchings stableMatchings
    rw [Finset.filter_filter]
    apply congrArg Finset.card
    exact Finset.filter_congr (fun _ _ ↦ Iff.rfl)
  unfold expectedGoodStableCount
  simp_rw [heq]
  rw [h]
  simp_rw [fixedGoodEvent_probability_eq]
  simp

/-- The probability of the rank cutoff conditional on stability of the fixed diagonal.
This differs from `marketFirstProbability`, which selects a market before a stable outcome. -/
noncomputable def diagonalConditionalRankProbability (n : ℕ) (ε t : ℝ) : ℝ :=
  (profileMeasureWithWorkers n n).real (fixedGoodEvent (Equiv.refl (Fin n)) ε t) /
    (profileMeasureWithWorkers n n).real (fixedStableEvent (Equiv.refl (Fin n)) ε)

/-- The fixed-diagonal conditional law is exactly the ratio of expected matching counts.
The identity also holds with the real zero-denominator convention at arbitrary costs. -/
theorem diagonalConditionalRankProbability_eq_countBiasedProbability (n : ℕ) (ε t : ℝ) :
    diagonalConditionalRankProbability n ε t = countBiasedProbability n ε t := by
  unfold diagonalConditionalRankProbability countBiasedProbability
  rw [expectedGoodStableCount_eq, expectedStableCount_eq]
  have hc : (Fintype.card (PerfectMatching n) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  exact (mul_div_mul_left _ _ hc).symm

/-- The expected stable count is at least one at every nonnegative cost. -/
theorem one_le_expectedStableCount (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    1 ≤ expectedStableCount n ε := by
  have hi : Integrable (fun p : Profile n n ↦ (stableCount p ε : ℝ))
      (profileMeasureWithWorkers n n) := (memLp_stableCount n ε 1).integrable le_rfl
  have h := integral_mono (integrable_const (1 : ℝ)) hi (fun p ↦
    (show (1 : ℝ) ≤ (stableCount p ε : ℝ) by exact_mod_cast stableCount_pos p hε))
  simpa [expectedStableCount] using h

/-- Diagonal stability has positive probability at nonnegative cost. -/
theorem diagonalStableEvent_probability_pos (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 < (profileMeasureWithWorkers n n).real (fixedStableEvent (Equiv.refl (Fin n)) ε) := by
  have hpos : 0 < expectedStableCount n ε := lt_of_lt_of_le zero_lt_one
    (one_le_expectedStableCount n hε)
  rw [expectedStableCount_eq] at hpos
  exact (mul_pos_iff_of_pos_left (by exact_mod_cast Fintype.card_pos)).mp hpos

/-- At nonnegative cost, the covariance comparison needs no additional count hypothesis. -/
theorem countBiasedProbability_sub_marketFirstProbability_of_nonneg (n : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) (t : ℝ) :
    countBiasedProbability n ε t - marketFirstProbability n ε t =
      normalizedCountCovariance n ε t :=
  countBiasedProbability_sub_marketFirstProbability n ε t
    (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_expectedStableCount n hε)))

/-- The exact discrepancy between diagonal conditioning and market-first sampling. -/
theorem diagonalConditionalRankProbability_sub_marketFirstProbability (n : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) (t : ℝ) :
    diagonalConditionalRankProbability n ε t - marketFirstProbability n ε t =
      normalizedCountCovariance n ε t := by
  rw [diagonalConditionalRankProbability_eq_countBiasedProbability]
  exact countBiasedProbability_sub_marketFirstProbability_of_nonneg n hε t

end MarketFirstBridge
