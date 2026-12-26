/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.Probability

/-!
# The covariance obstruction to the market-first bridge

The count-weighted probability is a ratio of expectations. Its difference from the
market-first probability is exactly a normalized covariance. This finite identity does
not assert either asymptotic rank law or the relabeling identity for a fixed matching.
-/

@[expose] public section

namespace MarketFirstBridge

open Filter MeasureTheory ProbabilityTheory SwitchingCostMatching

/-- The stable count is bounded by the number of all perfect matchings. -/
theorem stableCount_le_card {n : ℕ} (p : Profile n n) (ε : ℝ) :
    stableCount p ε ≤ Fintype.card (PerfectMatching n) := by
  exact Finset.card_le_univ _

/-- Stable counts belong to every finite-measure $L^q$ space. -/
theorem memLp_stableCount (n : ℕ) (ε : ℝ) (q : ENNReal) :
    MemLp (fun p : Profile n n ↦ (stableCount p ε : ℝ)) q
      (profileMeasureWithWorkers n n) := by
  have hm : Measurable (fun p : Profile n n ↦ (stableCount p ε : ℝ)) :=
    (Measurable.of_discrete (f := fun r : ℕ ↦ (r : ℝ))).comp
      (measurable_stableCount n ε)
  refine MemLp.of_bound hm.aestronglyMeasurable (Fintype.card (PerfectMatching n))
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast stableCount_le_card p ε

/-- Cutoff counts belong to every finite-measure $L^q$ space. -/
theorem memLp_goodStableCount (n : ℕ) (ε t : ℝ) (q : ENNReal) :
    MemLp (fun p : Profile n n ↦ (goodStableCount p ε t : ℝ)) q
      (profileMeasureWithWorkers n n) := by
  have hm : Measurable (fun p : Profile n n ↦ (goodStableCount p ε t : ℝ)) :=
    (Measurable.of_discrete (f := fun r : ℕ ↦ (r : ℝ))).comp
      (measurable_goodStableCount n ε t)
  refine MemLp.of_bound hm.aestronglyMeasurable (Fintype.card (PerfectMatching n))
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (goodStableCount_le_stableCount p ε t).trans (stableCount_le_card p ε)

/-- Within-market fractions belong to every finite-measure $L^q$ space. -/
theorem memLp_withinMarketProbability (n : ℕ) (ε t : ℝ) (q : ENNReal) :
    MemLp (fun p : Profile n n ↦ withinMarketProbability p ε t) q
      (profileMeasureWithWorkers n n) := by
  refine MemLp.of_bound (measurable_withinMarketProbability n ε t).aestronglyMeasurable 1
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (withinMarketProbability_nonneg p ε t)]
  exact withinMarketProbability_le_one p ε t

/-- The expected number of stable matchings under the ordinary market law. -/
noncomputable def expectedStableCount (n : ℕ) (ε : ℝ) : ℝ :=
  ∫ p, (stableCount p ε : ℝ) ∂profileMeasureWithWorkers n n

/-- The expected number of stable matchings satisfying the firm-rank cutoff. -/
noncomputable def expectedGoodStableCount (n : ℕ) (ε t : ℝ) : ℝ :=
  ∫ p, (goodStableCount p ε t : ℝ) ∂profileMeasureWithWorkers n n

/-- The ratio of expected counts. This weights markets in proportion to their stable count. -/
noncomputable def countBiasedProbability (n : ℕ) (ε t : ℝ) : ℝ :=
  expectedGoodStableCount n ε t / expectedStableCount n ε

/-- The covariance between the stable count and the within-market fraction, divided by the
expected stable count. -/
noncomputable def normalizedCountCovariance (n : ℕ) (ε t : ℝ) : ℝ :=
  covariance (fun p : Profile n n ↦ (stableCount p ε : ℝ))
    (fun p ↦ withinMarketProbability p ε t) (profileMeasureWithWorkers n n) /
      expectedStableCount n ε

/-- The unnormalized covariance is the discrepancy between the two count expressions. -/
theorem count_covariance_eq (n : ℕ) (ε t : ℝ) :
    covariance (fun p : Profile n n ↦ (stableCount p ε : ℝ))
      (fun p ↦ withinMarketProbability p ε t) (profileMeasureWithWorkers n n) =
        expectedGoodStableCount n ε t -
          expectedStableCount n ε * marketFirstProbability n ε t := by
  rw [covariance_eq_sub (memLp_stableCount n ε 2) (memLp_withinMarketProbability n ε t 2)]
  change (∫ p, (stableCount p ε : ℝ) * withinMarketProbability p ε t
    ∂profileMeasureWithWorkers n n) - _ = _
  simp_rw [stableCount_mul_withinMarketProbability]
  rfl

/-- The difference between a ratio of expected counts and the expected within-market ratio
is exactly the normalized covariance, whenever the expected stable count is nonzero. -/
theorem countBiasedProbability_sub_marketFirstProbability (n : ℕ) (ε t : ℝ)
    (hcount : expectedStableCount n ε ≠ 0) :
    countBiasedProbability n ε t - marketFirstProbability n ε t =
      normalizedCountCovariance n ε t := by
  unfold normalizedCountCovariance countBiasedProbability
  rw [count_covariance_eq]
  field_simp

end MarketFirstBridge
