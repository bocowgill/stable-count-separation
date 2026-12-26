/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.StableCountMeanDeficit
public import MarketFirstBridge.StableCountReferenceShape
public import MarketFirstBridge.StableCountConditionedShape
public import MarketFirstBridge.StableCountRates

/-! # Combining good assigned marks and conditional concentration -/

@[expose] public section

namespace MarketFirstBridge.StableCountSeparation

open MeasureTheory ProbabilityTheory Set SwitchingCostMatching TargetFour
open scoped ENNReal

/-- Restricted product of permitted off-diagonal cells before normalization. -/
noncomputable def restrictedOffCells {n : ℕ} (a : ℝ) (u : Fin n → MarksCell) :
    Measure (OffDiagonal n → MarksCell) :=
  Measure.pi fun e : OffDiagonal n ↦ marksCellMeasure.restrict (permittedCell a u e)

private theorem permittedCell_mass_ne_zero {n : ℕ} {a : ℝ} (ha : a ∈ Ioo 0 1)
    (u : Fin n → MarksCell) (e : OffDiagonal n) :
    marksCellMeasure (permittedCell a u e) ≠ 0 := by
  have hx : a * (u e.val.1).1.val ≤ a :=
    mul_le_of_le_one_right ha.1.le (u e.val.1).1.property.2
  have hy : a * (u e.val.2).2.val ≤ 1 :=
    (mul_le_of_le_one_left (u e.val.2).2.property.1 ha.2.le).trans (u e.val.2).2.property.2
  have hp : (a * (u e.val.1).1.val) * (a * (u e.val.2).2.val) < 1 :=
    (mul_le_of_le_one_right (mul_nonneg ha.1.le (u e.val.1).1.property.1) hy).trans_lt
      (hx.trans_lt ha.2)
  intro hz
  have h := measureReal_permittedCell (show a ∈ Icc 0 1 from ⟨ha.1.le, ha.2.le⟩) u e
  rw [measureReal_def, hz, ENNReal.toReal_zero] at h
  linarith

theorem restrictedOffCells_apply {n : ℕ} {a : ℝ} (ha : a ∈ Ioo 0 1) (u : Fin n → MarksCell)
    {V : Set (OffDiagonal n → MarksCell)} (hV : MeasurableSet V) :
    restrictedOffCells a u V = restrictedOffCells a u univ * conditionedOffCells a u V := by
  let μ : Measure (OffDiagonal n → MarksCell) := Measure.pi fun _ ↦ marksCellMeasure
  let B := univ.pi (permittedCell a u)
  have hμ : restrictedOffCells a u = μ.restrict B :=
    (Measure.restrict_pi_pi (fun _ : OffDiagonal n ↦ marksCellMeasure) (permittedCell a u)).symm
  have hne : μ B ≠ 0 := by
    rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr fun e _ ↦ permittedCell_mass_ne_zero ha u e
  rw [hμ, Measure.restrict_apply hV, Measure.restrict_apply_univ,
    ← cond_offCells_eq a u (permittedCell_mass_ne_zero ha u), cond_apply' hV, inter_comm B,
    ← mul_assoc, ENNReal.mul_inv_cancel hne (measure_ne_top μ B), one_mul]

/-- Conditional detector failure on a good assigned shape is at most the off-diagonal
upper-tail bound. -/
theorem conditionedOffCells_detector_failure {n : ℕ} (hn : 0 < n) {a h L d v : ℝ}
    (ha : a ∈ Ioo 0 1) (hh : h ∈ Icc 0 (1 / 6)) (hL : 0 ≤ L)
    (hmax : 16 * L ^ 2 ≤ n)
    (hd : 0 ≤ d) (hv : 0 ≤ v) (hvn : v ≤ 4 * n)
    (hmargin : d + 2 / n + v + 8 ≤ (n : ℝ) * (clipMean ^ 2 - pairCDF a - 10 * h))
    (u : Fin n → MarksCell) (hgood : assignedShape (discountedAssigned a u) ∈ goodShape n a h L) :
    conditionedOffCells a u {w | assembleProfile u w ∈ (detectorMarks n d)ᶜ} ≤
      ENNReal.ofReal (Real.exp (-(v ^ 2 / (8 * n)))) := by
  let s := (∑ i, a * (u i).1.val) / (n : ℝ)
  let t := (∑ i, a * (u i).2.val) / (n : ℝ)
  let m := ∑ e : OffDiagonal n, cellProbability s t (a * (u e.val.1).1.val) (a * (u e.val.2).2.val)
  let p := ∑ i, (markTest s t).indicator (1 : MarksCell → ℝ) (u i)
  obtain ⟨hs, ht, ha', hmean⟩ := plantedMean_le_of_goodShape hn ⟨ha.1, ha.2.le⟩ hh hL hmax
    hmargin u hgood
  change s ∈ Icc 0 1 at hs
  change t ∈ Icc 0 1 at ht
  change (n : ℝ) ^ 2 * s * t ≤ 2 * n at ha'
  change p + m ≤ (n : ℝ) ^ 2 * s * t - (d + 2 / n + v) at hmean
  have hp : 0 ≤ p := Finset.sum_nonneg fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hm : m ≤ 2 * n := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    linarith [show 0 ≤ 2 / (n : ℝ) by positivity]
  have he := conditionedOffCells_upper_tail (a := a) (s := s) (t := t) (d := v)
    (M := 2 * n) ⟨ha.1.le, ha.2.le⟩ hs ht u (permittedCell_mass_ne_zero ha u)
    (by positivity) hv (by linarith) hm
  let E := {w : OffDiagonal n → MarksCell | m + v ≤
    ∑ e, (markTest s t).indicator (1 : MarksCell → ℝ) (w e)}
  have hsub : {w | assembleProfile u w ∈ (detectorMarks n d)ᶜ} ⊆ E := by
    intro w hw
    by_contra h
    apply hw
    apply mem_detectorMarks_of_rectangle hn hs ht ha'
    rw [rectangleCount_assemble]
    change (p + ∑ e, (markTest s t).indicator (1 : MarksCell → ℝ) (w e)) ≤ _
    change ¬ m + v ≤ (∑ e, (markTest s t).indicator (1 : MarksCell → ℝ) (w e)) at h
    linarith [lt_of_not_ge h]
  let (e : OffDiagonal n) : IsProbabilityMeasure (cond marksCellMeasure (permittedCell a u e)) :=
    cond_isProbabilityMeasure (permittedCell_mass_ne_zero ha u e)
  let : IsProbabilityMeasure (conditionedOffCells a u) := by
    unfold conditionedOffCells
    infer_instance
  refine (measure_mono hsub).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top (conditionedOffCells a u) E)]
  apply ENNReal.ofReal_le_ofReal
  rw [show (8 : ℝ) * n = 4 * (2 * n) by ring]
  exact he

/-- Failure of the profile detector under diagonal stability is bounded by the sum of
the bad assigned-shape mass and the off-diagonal fluctuation term. -/
theorem diagonal_detector_failure_le {n : ℕ} (hn : 0 < n) {a h L d v : ℝ}
    (ha : a ∈ Ioo 0 1) (hh : h ∈ Icc 0 (1 / 6)) (hL : 0 ≤ L)
    (hmax : 16 * L ^ 2 ≤ n) (hd : 0 ≤ d) (hv : 0 ≤ v) (hvn : v ≤ 4 * n)
    (hmargin : d + 2 / n + v + 8 ≤ (n : ℝ) * (clipMean ^ 2 - pairCDF a - 10 * h)) :
    marksProfileMeasure n n {p | p ∈ (detectorMarks n d)ᶜ ∧ p ∈ stableMarkEvent n a} ≤
      marksProfileMeasure n n
        {p | assignedShape (discountedAssigned a (assignedCells (diagonal n) p)) ∈
          (goodShape n a h L)ᶜ ∧ p ∈ stableMarkEvent n a} +
      marksProfileMeasure n n (stableMarkEvent n a) *
        ENNReal.ofReal (Real.exp (-(v ^ 2 / (8 * n)))) := by
  let E := (detectorMarks n d)ᶜ
  let B := (assignedShape ∘ discountedAssigned a) ⁻¹' (goodShape n a h L)ᶜ
  let W (u : Fin n → MarksCell) := (restrictedOffCells a u) univ
  let μ := Measure.pi (fun _ : Fin n ↦ marksCellMeasure)
  let k := ENNReal.ofReal (Real.exp (-(v ^ 2 / (8 * n))))
  have hB : MeasurableSet B := (measurableSet_goodShape n a h L).compl.preimage
    ((measurable_assignedShape n).comp (measurable_discountedAssigned n a))
  have hW : Measurable W := by
    have ha' : a ∈ Icc 0 1 := ⟨ha.1.le, ha.2.le⟩
    simp only [W, restrictedOffCells, restrictedOffCells_univ ha']
    unfold stabilityKernel
    fun_prop
  have e₁ := measure_stable_inter_eq_lintegral a (measurableSet_detectorMarks n d).compl
  have e₂ := measure_stable_inter_eq_lintegral a
    (hB.preimage (measurePreserving_assignedCells (diagonal n)).measurable)
  have e₃ := measure_stable_inter_eq_lintegral (n := n) a (E := univ) MeasurableSet.univ
  have hdiag : marksProfileMeasure n n (stableMarkEvent n a) = ∫⁻ u, W u ∂μ := by
    change marksProfileMeasure n n
      {p | MarksStable (fun i j ↦ (p i j).1.val) (fun i j ↦ (p i j).2.val) a (diagonal n)} = _
    simpa only [mem_univ, true_and, ofPred_true, W, μ, restrictedOffCells] using e₃
  have hbad : marksProfileMeasure n n
        {p | assignedShape (discountedAssigned a (assignedCells (diagonal n) p)) ∈
          (goodShape n a h L)ᶜ ∧ p ∈ stableMarkEvent n a} = ∫⁻ u, B.indicator W u ∂μ := by
    rw [show {p | assignedShape (discountedAssigned a (assignedCells (diagonal n) p)) ∈
          (goodShape n a h L)ᶜ ∧ p ∈ stableMarkEvent n a} =
      {p | p ∈ (assignedCells (diagonal n)) ⁻¹' B ∧ MarksStable (fun i j ↦ (p i j).1.val)
        (fun i j ↦ (p i j).2.val) a (diagonal n)} from rfl, e₂]
    apply lintegral_congr
    intro u
    have he : {w | assembleProfile u w ∈ assignedCells (diagonal n) ⁻¹' B} =
        {w | u ∈ B} := by
      ext w
      have hdiag : assignedCells (diagonal n) (assembleProfile u w) = u := by
        funext i
        simp [assignedCells, assembleProfile]
      change assignedCells (diagonal n) (assembleProfile u w) ∈ B ↔ u ∈ B
      rw [hdiag]
    rw [he]
    by_cases hu : u ∈ B
    · simp only [hu, ofPred_true, indicator_of_mem, W, restrictedOffCells]
    · simp [hu]
  rw [hbad, hdiag, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left ((hW.indicator hB)), show
      {p | p ∈ (detectorMarks n d)ᶜ ∧ p ∈ stableMarkEvent n a} =
      {p | p ∈ E ∧ MarksStable (fun i j ↦ (p i j).1.val)
        (fun i j ↦ (p i j).2.val) a (diagonal n)} from rfl, e₁]
  apply lintegral_mono
  intro u
  let V : Set (OffDiagonal n → MarksCell) := {w | assembleProfile u w ∈ E}
  have hV : MeasurableSet V := (measurableSet_detectorMarks n d).compl.preimage
    ((measurable_assembleProfile n).comp (measurable_const.prodMk measurable_id))
  change restrictedOffCells a u V ≤ B.indicator W u + W u * k
  by_cases hu : u ∈ B
  · rw [indicator_of_mem hu]
    exact (measure_mono (subset_univ _)).trans (le_self_add)
  · rw [indicator_of_notMem hu, zero_add, restrictedOffCells_apply ha u hV]
    exact mul_le_mul_right (a := W u) (conditionedOffCells_detector_failure hn ha hh hL
      hmax hd hv hvn hmargin u (not_not.mp hu))

end MarketFirstBridge.StableCountSeparation
