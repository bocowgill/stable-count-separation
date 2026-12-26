/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.StableCountChernoff
public import MarketFirstBridge.StableCountSeparation
public import MarketFirstBridge.TargetFourUniformLaw

/-!
# A measurable rectangle detector in a balanced market

A grid rectangle is flagged when the number of cells it contains is below its ordinary
expectation by a prescribed amount. The same detector can be evaluated before or after
relabeling the workers.
-/

@[expose] public section

namespace MarketFirstBridge.StableCountSeparation

open MeasureTheory ProbabilityTheory Set SwitchingCostMatching TargetFour
open scoped ENNReal

/-- The joint mark test for one cell. -/
def markTest (s t : ℝ) : Set MarksCell :=
  {z | (z.1 : ℝ) ≤ s ∧ (z.2 : ℝ) ≤ t}

theorem measurableSet_markTest (s t : ℝ) : MeasurableSet (markTest s t) :=
  (measurableSet_le (measurable_subtypeVal.comp measurable_fst) measurable_const).inter
    (measurableSet_le (measurable_subtypeVal.comp measurable_snd) measurable_const)

theorem measureReal_markTest {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    marksCellMeasure.real (markTest s t) = s * t := by
  let a : unitInterval := ⟨s, hs⟩
  let b : unitInterval := ⟨t, ht⟩
  change (volume.prod volume : Measure MarksCell).real (Iic a ×ˢ Iic b) = s * t
  rw [measureReal_prod_prod]
  simp [measureReal_def, unitInterval.volume_Iic, a, b, ENNReal.toReal_ofReal hs.1,
    ENNReal.toReal_ofReal ht.1]

/-- The real-valued count of cells passing a rectangle test. -/
noncomputable def rectangleCount {n : ℕ} (s t : ℝ) (p : MarksProfile n n) : ℝ :=
  ∑ e : Fin n × Fin n, (markTest s t).indicator 1 (p e.1 e.2)

theorem measurable_rectangleCount (n : ℕ) (s t : ℝ) :
    Measurable (rectangleCount (n := n) s t) := by
  unfold rectangleCount
  refine Finset.measurable_sum _ fun e _ ↦ ?_
  exact (measurable_one.indicator (measurableSet_markTest s t)).comp
    ((measurable_pi_apply e.2).comp (measurable_pi_apply e.1))

theorem rectangleCount_mono {n : ℕ} {s s' t t' : ℝ} (hs : s ≤ s') (ht : t ≤ t')
    (p : MarksProfile n n) : rectangleCount s t p ≤ rectangleCount s' t' p := by
  apply Finset.sum_le_sum
  intro e _
  by_cases he : p e.1 e.2 ∈ markTest s t
  · have he' : p e.1 e.2 ∈ markTest s' t' := ⟨he.1.trans hs, he.2.trans ht⟩
    simp [he, he']
  · rw [indicator_of_notMem he]
    exact indicator_nonneg (fun _ _ ↦ zero_le_one) _

theorem rectangleCount_relabel {n : ℕ} (p : Profile n n) (M : PerfectMatching n) (s t : ℝ) :
    rectangleCount s t (profileUniformMarks (workerProfileEquiv M p)) =
      rectangleCount s t (profileUniformMarks p) := by
  unfold rectangleCount profileUniformMarks
  simp only [workerProfileEquiv_apply, relabelWorkers_apply]
  exact (Equiv.prodCongr (Equiv.refl (Fin n)) M).sum_comp
    (fun e : Fin n × Fin n ↦ (markTest s t).indicator (1 : MarksCell → ℝ)
      (uniformMark (p (false, e.1, e.2)), uniformMark (p (true, e.1, e.2))))

private theorem measurePreserving_flatten (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin n) (Fin n) MarksCell).symm
      (marksProfileMeasure n n) (Measure.pi fun _ : Fin n × Fin n ↦ marksCellMeasure) := by
  refine ⟨(MeasurableEquiv.curry (Fin n) (Fin n) MarksCell).symm.measurable,
    (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  rw [MeasurableEquiv.map_apply]
  have he : (MeasurableEquiv.curry (Fin n) (Fin n) MarksCell).symm ⁻¹' (univ.pi s) =
      univ.pi (fun i ↦ univ.pi (fun j ↦ s (i, j))) := by
    ext x
    simp [MeasurableEquiv.coe_curry_symm, Function.uncurry, Prod.forall]
  simp only [he, marksProfileMeasure, marksRowMeasure, Measure.pi_pi, Fintype.prod_prod_type]

/-- Under ordinary sampling, a rectangle count has the lower-tail estimate for independent
indicators, with the area bound supplying the variance parameter. -/
theorem measure_rectangleCount_le (n : ℕ) {s t d : ℝ} (hn : 0 < n)
    (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (harea : (n : ℝ) ^ 2 * s * t ≤ 2 * n)
    (hd : 0 ≤ d) (hdn : d ≤ 4 * n) :
    marksProfileMeasure n n {p | rectangleCount s t p ≤ (n : ℝ) ^ 2 * s * t - d} ≤
      ENNReal.ofReal (Real.exp (-(d ^ 2 / (8 * n)))) := by
  let ι := Fin n × Fin n
  let μ : Measure (ι → MarksCell) := Measure.pi fun _ ↦ marksCellMeasure
  let f : MarksCell → ℝ := (markTest s t).indicator 1
  let X (e : ι) (x : ι → MarksCell) := f (x e)
  have hf : Measurable f := measurable_one.indicator (measurableSet_markTest s t)
  have hX : iIndepFun X μ :=
    (iIndepFun_pi (μ := fun _ : ι ↦ marksCellMeasure) (X := fun _ ↦ id)
      (fun _ ↦ aemeasurable_id)).comp (fun _ ↦ f) (fun _ ↦ hf)
  have hm (i : ι) : Measurable (X i) := hf.comp (measurable_pi_apply i)
  have hb (i : ι) (p : ι → MarksCell) : X i p ∈ Icc (0 : ℝ) 1 := by
    rcases em (p i ∈ markTest s t) with h | h <;> simp [X, f, h]
  have hmean (i : ι) : ∫ p, X i p ∂μ = s * t := by
    have he := integral_map (μ := μ) (measurable_pi_apply i).aemeasurable
      (f := f) hf.aestronglyMeasurable
    rw [(measurePreserving_eval (fun _ : ι ↦ marksCellMeasure) i).map_eq] at he
    change ∫ p, f (p i) ∂μ = s * t
    rw [← he]
    simp only [f, integral_indicator_one (measurableSet_markTest s t), measureReal_markTest hs ht]
  have hsum : (∑ i, ∫ p, X i p ∂μ) = (n : ℝ) ^ 2 * s * t := by
    simp_rw [hmean]
    simp [ι, pow_two, mul_assoc]
  have hbound := measureReal_sum_le_mean_sub hX hm hb
    (M := 2 * n) (d := d) (by positivity) (by rwa [hsum]) hd (by linarith)
  rw [hsum, show (4 : ℝ) * (2 * n) = 8 * n by ring] at hbound
  let B : Set (ι → MarksCell) := {p | (∑ i, X i p) ≤ (n : ℝ) ^ 2 * s * t - d}
  have hB : MeasurableSet B := measurableSet_le (Finset.measurable_sum _ fun e _ ↦ hm e)
    measurable_const
  change marksProfileMeasure n n ((MeasurableEquiv.curry (Fin n) (Fin n) MarksCell).symm ⁻¹' B)
    ≤ _
  rw [(measurePreserving_flatten n).measure_preimage hB.nullMeasurableSet]
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ B)]
  exact ENNReal.ofReal_le_ofReal hbound

/-- A uniform additive grid of spacing (1/n^3) on the mark interval. -/
noncomputable def gridCoord {n : ℕ} (i : Fin (n ^ 3 + 1)) : ℝ := (i.val : ℝ) / (n : ℝ) ^ 3

theorem gridCoord_mem_Icc {n : ℕ} (i : Fin (n ^ 3 + 1)) : gridCoord i ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by unfold gridCoord; positivity, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [gridCoord]
  · apply (div_le_one (by positivity)).mpr
    exact_mod_cast Nat.lt_succ_iff.mp i.isLt

/-- A grid rectangle of ordinary expected count at most (2n) shows a deficit of size (d). -/
def detectorMarks (n : ℕ) (d : ℝ) : Set (MarksProfile n n) :=
  ⋃ ij : Fin (n ^ 3 + 1) × Fin (n ^ 3 + 1),
    {p | (n : ℝ) ^ 2 * gridCoord ij.1 * gridCoord ij.2 ≤ 2 * n ∧
      rectangleCount (gridCoord ij.1) (gridCoord ij.2) p ≤
        (n : ℝ) ^ 2 * gridCoord ij.1 * gridCoord ij.2 - d}

theorem measurableSet_detectorMarks (n : ℕ) (d : ℝ) : MeasurableSet (detectorMarks n d) := by
  apply MeasurableSet.iUnion
  intro ij
  by_cases h : (n : ℝ) ^ 2 * gridCoord ij.1 * gridCoord ij.2 ≤ 2 * n
  · simpa only [h, true_and] using
      (measurableSet_le (measurable_rectangleCount n (gridCoord ij.1) (gridCoord ij.2))
        (measurable_const (a := (n : ℝ) ^ 2 * gridCoord ij.1 * gridCoord ij.2 - d)))
  · simp [h]

/-- The same detector evaluated on utility profiles. -/
noncomputable def detector (n : ℕ) (d : ℝ) : Set (Profile n n) :=
  profileUniformMarks ⁻¹' detectorMarks n d

theorem measurableSet_detector (n : ℕ) (d : ℝ) : MeasurableSet (detector n d) :=
  (measurableSet_detectorMarks n d).preimage (measurePreserving_profileUniformMarks n n).measurable

theorem preimage_workerProfileEquiv_detector {n : ℕ} (M : PerfectMatching n) (d : ℝ) :
    workerProfileEquiv M ⁻¹' detector n d = detector n d := by
  ext p
  simp only [detector, detectorMarks, mem_preimage, mem_iUnion, mem_ofPred_eq,
    rectangleCount_relabel]

/-- The ordinary-market false positive bound, including the number of grid rectangles. -/
theorem ordinary_detector_bound {n : ℕ} {d : ℝ} (hn : 0 < n) (hd : 0 ≤ d) (hdn : d ≤ 4 * n) :
    profileMeasureWithWorkers n n (detector n d) ≤
      (↑((n ^ 3 + 1) ^ 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(d ^ 2 / (8 * n)))) := by
  rw [detector, (measurePreserving_profileUniformMarks n n).measure_preimage
    (measurableSet_detectorMarks n d).nullMeasurableSet]
  unfold detectorMarks
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _ : Fin (n ^ 3 + 1) × Fin (n ^ 3 + 1),
        ENNReal.ofReal (Real.exp (-(d ^ 2 / (8 * n)))) := by
      apply Finset.sum_le_sum
      intro ij _
      by_cases h : (n : ℝ) ^ 2 * gridCoord ij.1 * gridCoord ij.2 ≤ 2 * n
      · simpa only [h, true_and] using
          measure_rectangleCount_le n hn (gridCoord_mem_Icc ij.1) (gridCoord_mem_Icc ij.2) h hd hdn
      · simp [h]
    _ = _ := by simp [pow_two, nsmul_eq_mul]

end MarketFirstBridge.StableCountSeparation
