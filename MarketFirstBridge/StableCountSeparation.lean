/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.Relabeling

/-!
# Ordinary and count-weighted balanced markets

This file states the quantitative separation problem in the shared market model and proves
the finite change-of-measure bounds used to turn a detector into a stable-count tail bound.
-/

@[expose] public section

namespace MarketFirstBridge.StableCountSeparation

open Filter MeasureTheory ProbabilityTheory Set SwitchingCostMatching
open scoped ENNReal Topology

/-- The count of stable matchings relative to its ordinary-market expectation. -/
noncomputable def relativeCount {n : ℕ} (ε : ℝ) (p : Profile n n) : ℝ≥0∞ :=
  ENNReal.ofReal ((stableCount p ε : ℝ) / expectedStableCount n ε)

theorem measurable_relativeCount (n : ℕ) (ε : ℝ) :
    Measurable (relativeCount (n := n) ε) := by
  unfold relativeCount
  exact ((Measurable.of_discrete.comp (measurable_stableCount n ε)).div_const _).ennreal_ofReal

/-- The market law weighted by its number of stable matchings. -/
noncomputable def countWeightedMarket (n : ℕ) (ε : ℝ) : Measure (Profile n n) :=
  (profileMeasureWithWorkers n n).withDensity (relativeCount ε)

theorem isProbabilityMeasure_countWeightedMarket (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsProbabilityMeasure (countWeightedMarket n ε) := by
  have he : 0 < expectedStableCount n ε := zero_lt_one.trans_le (one_le_expectedStableCount n hε)
  have hi := memLp_one_iff_integrable.mp (memLp_stableCount n ε 1)
  refine ⟨?_⟩
  rw [countWeightedMarket, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ p, ENNReal.ofReal ((stableCount p ε : ℝ) / expectedStableCount n ε)
    ∂profileMeasureWithWorkers n n) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const _) (ae_of_all _ fun p ↦
    div_nonneg (Nat.cast_nonneg _) he.le), integral_div, ← expectedStableCount]
  simp [he.ne']

/-- On an event invariant under relabeling workers, the count-weighted market probability
equals the probability conditioned on stability of the diagonal matching. -/
theorem countWeightedMarket_eq_diagonal_conditioned {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {E : Set (Profile n n)} (hE : MeasurableSet E)
    (hinv : ∀ (M : PerfectMatching n), workerProfileEquiv M ⁻¹' E = E) :
    countWeightedMarket n ε E = profileMeasureWithWorkers n n
      (E ∩ fixedStableEvent (Equiv.refl (Fin n)) ε) /
        profileMeasureWithWorkers n n (fixedStableEvent (Equiv.refl (Fin n)) ε) := by
  classical
  let P := profileMeasureWithWorkers n n
  let D := fixedStableEvent (Equiv.refl (Fin n)) ε
  let F := Fintype.card (PerfectMatching n)
  have hd := diagonalStableEvent_probability_pos n hε
  have hD : P D ≠ 0 := by exact fun h ↦ hd.ne' (by simp [measureReal_def, P, D, h])
  have hF : (F : ℝ≥0∞) ≠ 0 := by simp [F, Fintype.card_ne_zero]
  have hX (p : Profile n n) : relativeCount ε p =
      (∑ M : PerfectMatching n, (fixedStableEvent M ε).indicator 1 p) *
        ((F : ℝ≥0∞) * P D)⁻¹ := by
    unfold relativeCount
    rw [expectedStableCount_eq, ENNReal.ofReal_div_of_pos (by positivity)]
    have hN : (∑ M : PerfectMatching n, (fixedStableEvent M ε).indicator 1 p) =
        (stableCount p ε : ℝ≥0∞) := by
      simp only [stableCount, stableMatchings, fixedStableEvent, Set.indicator_apply,
        Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Set.mem_ofPred_eq, Pi.one_apply]
    rw [hN, ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      div_eq_mul_inv]
  have htransport (M : PerfectMatching n) : P (E ∩ fixedStableEvent M ε) = P (E ∩ D) := by
    have hDmeas : MeasurableSet D := measurableSet_isStable n ε (Equiv.refl (Fin n))
    have hmap : P ((workerProfileEquiv M) ⁻¹' (E ∩ D)) = P (E ∩ D) :=
      (measurePreserving_workerProfileEquiv M).measure_preimage (hE.inter hDmeas).nullMeasurableSet
    have hpre : workerProfileEquiv M ⁻¹' D = fixedStableEvent M ε := by
      ext p
      change SwitchingCostMatching.IsStable (workerProfileEquiv M p) ε (Equiv.refl (Fin n)).toEmbedding ↔
        SwitchingCostMatching.IsStable p ε M.toEmbedding
      rw [workerProfileEquiv_apply, isStable_relabelWorkers]
    rw [← hmap, preimage_inter, hinv, hpre]
  rw [countWeightedMarket, withDensity_apply _ hE]
  simp_rw [hX]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (mul_ne_zero hF hD)),
    lintegral_finsetSum _ (fun M _ ↦ measurable_one.indicator
      (show MeasurableSet (fixedStableEvent M ε) from measurableSet_isStable n ε M))]
  have hrestrict (M : PerfectMatching n) :
      ∫⁻ p, (fixedStableEvent M ε).indicator 1 p ∂P.restrict E = P (E ∩ D) := by
    have hmeas : MeasurableSet (fixedStableEvent M ε) := measurableSet_isStable n ε M
    rw [lintegral_indicator_one hmeas, Measure.restrict_apply hmeas, inter_comm, htransport]
  change (∑ M : PerfectMatching n,
    ∫⁻ p, (fixedStableEvent M ε).indicator 1 p ∂P.restrict E) * ((F : ℝ≥0∞) * P D)⁻¹ = _
  simp_rw [hrestrict]
  change (((∑ _ : PerfectMatching n, P (E ∩ D)) : ℝ≥0∞) * ((F : ℝ≥0∞) * P D)⁻¹) = _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ENNReal.mul_inv (.inl hF) (.inl (by simp))]
  change (F : ℝ≥0∞) * P (E ∩ D) * ((F : ℝ≥0∞)⁻¹ * (P D)⁻¹) = _
  rw [show (F : ℝ≥0∞) * P (E ∩ D) * ((F : ℝ≥0∞)⁻¹ * (P D)⁻¹) =
    ((F : ℝ≥0∞) * (F : ℝ≥0∞)⁻¹) * (P (E ∩ D) * (P D)⁻¹) by ac_rfl,
    ENNReal.mul_inv_cancel hF (by simp), one_mul, div_eq_mul_inv]

/-- A detector upper bounds the ordinary probability of a large normalized stable count. -/
theorem mul_measure_relativeCount_ge_le {n : ℕ} {ε : ℝ} {E : Set (Profile n n)}
    (hE : MeasurableSet E) {b : ℝ≥0∞} (hb : b ≤ 1) :
    b * (profileMeasureWithWorkers n n) {p | b ≤ relativeCount ε p} ≤
      (profileMeasureWithWorkers n n) E + countWeightedMarket n ε Eᶜ := by
  let P := profileMeasureWithWorkers n n
  let A : Set (Profile n n) := {p | b ≤ relativeCount ε p}
  have hcover : A ⊆ E ∪ (A ∩ Eᶜ) := by
    intro p hp
    by_cases h : p ∈ E
    · exact Or.inl h
    · exact Or.inr ⟨hp, h⟩
  have htail : b * P (A ∩ Eᶜ) ≤ countWeightedMarket n ε Eᶜ := by
    rw [countWeightedMarket, withDensity_apply _ hE.compl]
    have h := mul_meas_ge_le_lintegral (μ := P.restrict Eᶜ) (measurable_relativeCount n ε) b
    rwa [Measure.restrict_apply (measurableSet_le measurable_const
      (measurable_relativeCount n ε))] at h
  calc
    b * P A ≤ b * (P E + P (A ∩ Eᶜ)) :=
      mul_le_mul_right (a := b) ((measure_mono hcover).trans (measure_union_le _ _))
    _ = b * P E + b * P (A ∩ Eᶜ) := mul_add _ _ _
    _ ≤ P E + countWeightedMarket n ε Eᶜ :=
      add_le_add (by simpa using mul_le_mul_left (a := P E) hb) htail

/-- If a detector's two error probabilities sum to at most (b^2), the ordinary probability
that the normalized count is at least (b) is at most (b). -/
theorem measure_relativeCount_ge_le_of_detector {n : ℕ} {ε : ℝ}
    {E : Set (Profile n n)} (hE : MeasurableSet E) {b : ℝ≥0∞} (hb₀ : b ≠ 0) (hb₁ : b ≤ 1)
    (h : (profileMeasureWithWorkers n n) E + countWeightedMarket n ε Eᶜ ≤ b * b) :
    (profileMeasureWithWorkers n n) {p | b ≤ relativeCount ε p} ≤ b :=
  (ENNReal.mul_le_mul_iff_right hb₀ (ne_top_of_le_ne_top ENNReal.one_ne_top hb₁)).mp
    ((mul_measure_relativeCount_ge_le hE hb₁).trans h)

/-- The quantitative market separation statement. Each witness is a measurable event in the
ordinary balanced exponential market, at the specified switching-cost schedule. -/
def QuantitativeSeparation : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ E : Set (Profile n n), MeasurableSet E ∧
    profileMeasureWithWorkers n n E + (countWeightedMarket n (switchingCost n)) Eᶜ ≤
      ENNReal.ofReal (Real.exp (-c * Real.log (n : ℝ) ^ 2))

/-- The exponential upper tail for normalized stable counts in ordinary markets. -/
def QuantitativeCountTail : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    profileMeasureWithWorkers n n
      {p | ENNReal.ofReal (Real.exp (-c * Real.log (n : ℝ) ^ 2)) ≤
        relativeCount (switchingCost n) p} ≤
      ENNReal.ofReal (Real.exp (-c * Real.log (n : ℝ) ^ 2))

theorem QuantitativeSeparation.countTail (h : QuantitativeSeparation) :
    QuantitativeCountTail := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c / 2, half_pos hc, ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨E, hE, hdet⟩ := hn
  let r : ℝ := -(c / 2) * Real.log (n : ℝ) ^ 2
  have hr : r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos hc).le) (sq_nonneg _)
  have hb₀ : ENNReal.ofReal (Real.exp r) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hb₁ : ENNReal.ofReal (Real.exp r) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr hr)
  refine measure_relativeCount_ge_le_of_detector hE hb₀ hb₁ ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  have he : r + r = -c * Real.log (n : ℝ) ^ 2 := by dsimp [r]; ring
  rwa [he]

end MarketFirstBridge.StableCountSeparation
