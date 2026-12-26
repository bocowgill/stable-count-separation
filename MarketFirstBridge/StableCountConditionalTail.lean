/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.StableCountPlantedLaw
public import MarketFirstBridge.StableCountDeficit

/-! # Rectangle counts conditional on the assigned marks and stability -/

@[expose] public section

namespace MarketFirstBridge.StableCountSeparation

open MeasureTheory ProbabilityTheory Set SwitchingCostMatching TargetFour
open scoped ENNReal

private theorem sum_offDiagonal {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ e : OffDiagonal n, f e.val.1 e.val.2) = ∑ i, ∑ j ∈ Finset.univ.erase i, f i j := by
  classical
  let g (e : Fin n × Fin n) : ℝ := if e.2 ≠ e.1 then f e.1 e.2 else 0
  have hg := Fintype.sum_subtype_add_sum_subtype (fun e : Fin n × Fin n ↦ e.2 ≠ e.1) g
  have htrue (e : OffDiagonal n) : g e.val = f e.val.1 e.val.2 := ite_eq_left e.property
  have hfalse (e : {e : Fin n × Fin n // ¬ e.2 ≠ e.1}) : g e.val = 0 := ite_eq_right e.property
  simp only [hfalse, Finset.sum_const_zero, add_zero] at hg
  change (∑ e : OffDiagonal n, g e.val) = _ at hg
  simp only [htrue] at hg
  rw [hg, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.filter_ne, Finset.sum_filter]
  simp only [g, ne_comm]

/-- Separate the deterministic diagonal count from the other cells. -/
theorem rectangleCount_assemble {n : ℕ} (s t : ℝ) (u : Fin n → MarksCell)
    (v : OffDiagonal n → MarksCell) : rectangleCount s t (assembleProfile u v) =
      (∑ i, (markTest s t).indicator (1 : MarksCell → ℝ) (u i)) +
        ∑ e : OffDiagonal n, (markTest s t).indicator (1 : MarksCell → ℝ) (v e) := by
  classical
  let F (e : Fin n × Fin n) := (markTest s t).indicator (1 : MarksCell → ℝ)
    (assembleProfile u v e.1 e.2)
  have h := Fintype.sum_subtype_add_sum_subtype (fun e : Fin n × Fin n ↦ e.2 ≠ e.1) F
  let D := {e : Fin n × Fin n // ¬ e.2 ≠ e.1}
  let e : Fin n ≃ D :=
    { toFun := fun i ↦ ⟨(i, i), by simp⟩
      invFun := fun z ↦ z.val.1
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ Subtype.ext (Prod.ext rfl (not_ne_iff.mp z.property).symm) }
  have hdet : (∑ z : D, F z.val) = ∑ i, (markTest s t).indicator (1 : MarksCell → ℝ) (u i) := by
    rw [← e.sum_comp]
    simp [e, F, assembleProfile]
  have hoff (j : OffDiagonal n) : F j.val = (markTest s t).indicator (1 : MarksCell → ℝ) (v j) := by
    have hj : j.val.2 ≠ j.val.1 := j.property
    simp only [F, assembleProfile, dite_eq_right hj]
  change (∑ j : OffDiagonal n, F j.val) + ∑ z : D, F z.val = _ at h
  simpa only [rectangleCount, F, hdet, hoff, add_comm] using h.symm

/-- Deterministic upper bound on the conditional mean contributed by the off-diagonal cells. -/
theorem sum_offCellProbability_le {n : ℕ} {s t : ℝ} {x y : Fin n → ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hxy : ∀ i j, x i * y j ≤ 1 / 2) :
    (∑ e : OffDiagonal n, cellProbability s t (x e.val.1) (y e.val.2)) ≤
      (n : ℝ) ^ 2 * s * t - (∑ i, min (x i) s) * (∑ j, min (y j) t) +
        2 * (s * t) * ((∑ i, x i) * ∑ j, y j) := by
  rw [sum_offDiagonal (fun i j ↦ cellProbability s t (x i) (y j))]
  exact sum_cellProbability_le hs ht hx hy hxy

/-- The product law of the off-diagonal cells, each conditioned on avoiding its block. -/
noncomputable def conditionedOffCells {n : ℕ} (a : ℝ) (u : Fin n → MarksCell) :
    Measure (OffDiagonal n → MarksCell) :=
  Measure.pi fun e ↦ cond marksCellMeasure (permittedCell a u e)

private theorem measureReal_Iic_inter_Iio (s t : unitInterval) :
    (volume : Measure unitInterval).real (Iic s ∩ Iio t) = min (s : ℝ) (t : ℝ) := by
  let m : unitInterval := min s t
  have hlow : Iio m ⊆ Iic s ∩ Iio t := by
    intro z hz
    change z < m at hz
    exact ⟨(hz.trans_le (min_le_left _ _)).le, hz.trans_le (min_le_right _ _)⟩
  have hhigh : Iic s ∩ Iio t ⊆ Iic m := by
    intro z hz
    change (z ≤ s ∧ z < t) at hz
    change z ≤ m
    exact le_min hz.1 hz.2.le
  have h₁ := measureReal_mono (μ := (volume : Measure unitInterval)) hlow
  have h₂ := measureReal_mono (μ := (volume : Measure unitInterval)) hhigh
  have hm₁ : (volume : Measure unitInterval).real (Iio m) = m := by
    simp [measureReal_def, unitInterval.volume_Iio, m.property.1]
  have hm₂ : (volume : Measure unitInterval).real (Iic m) = m := by
    simp [measureReal_def, unitInterval.volume_Iic, m.property.1]
  rw [hm₁] at h₁
  rw [hm₂] at h₂
  exact le_antisymm h₂ h₁

/-- The inclusion probability is the test area remaining after removing the overlap,
divided by the probability of avoiding a block. -/
theorem measureReal_cond_markTest {n : ℕ} {a s t : ℝ} (ha : a ∈ Icc 0 1)
    (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (u : Fin n → MarksCell) (e : OffDiagonal n) :
    (cond marksCellMeasure (permittedCell a u e)).real (markTest s t) =
      cellProbability s t (a * (u e.val.1).1.val) (a * (u e.val.2).2.val) := by
  let x : unitInterval :=
    ⟨a * (u e.val.1).1, mul_nonneg ha.1 (u e.val.1).1.property.1,
      (mul_le_of_le_one_left (u e.val.1).1.property.1 ha.2).trans (u e.val.1).1.property.2⟩
  let y : unitInterval :=
    ⟨a * (u e.val.2).2, mul_nonneg ha.1 (u e.val.2).2.property.1,
      (mul_le_of_le_one_left (u e.val.2).2.property.1 ha.2).trans (u e.val.2).2.property.2⟩
  let B := Iio x ×ˢ Iio y
  let T := markTest s t
  have hB : MeasurableSet B := measurableSet_Iio.prod measurableSet_Iio
  have hT : MeasurableSet T := measurableSet_markTest s t
  have hdiff : T \ B = permittedCell a u e ∩ T := by
    ext z
    change (z ∈ T ∧ z ∉ B) ↔ (z ∉ B ∧ z ∈ T)
    exact and_comm
  have hA : marksCellMeasure.real (T ∩ B) = min (x : ℝ) s * min (y : ℝ) t := by
    let s' : unitInterval := ⟨s, hs⟩
    let t' : unitInterval := ⟨t, ht⟩
    have he : T ∩ B = (Iic s' ∩ Iio x) ×ˢ (Iic t' ∩ Iio y) := by
      ext z
      change ((z.1 ≤ s' ∧ z.2 ≤ t') ∧ z.1 < x ∧ z.2 < y) ↔
        (z.1 ≤ s' ∧ z.1 < x) ∧ z.2 ≤ t' ∧ z.2 < y
      tauto
    rw [he, marksCellMeasure, measureReal_prod_prod, measureReal_Iic_inter_Iio,
      measureReal_Iic_inter_Iio, min_comm s (x : ℝ), min_comm t (y : ℝ)]
  rw [measureReal_def, cond_apply' hT, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, ← hdiff, ← div_eq_inv_mul,
    measureReal_permittedCell ha u e]
  have hsub := measureReal_inter_add_sdiff (μ := marksCellMeasure) (s := T) hB
  rw [hA, show marksCellMeasure.real T = s * t from measureReal_markTest hs ht] at hsub
  rw [show marksCellMeasure.real (T \ B) = s * t - min (x : ℝ) s * min (y : ℝ) t by linarith]
  rfl

/-- Normalizing the product of restricted cell laws recovers the product of their normalized
laws. -/
theorem cond_offCells_eq {n : ℕ} (a : ℝ) (u : Fin n → MarksCell)
    (hpos : ∀ e : OffDiagonal n, marksCellMeasure (permittedCell a u e) ≠ 0) :
    cond (Measure.pi fun _ : OffDiagonal n ↦ marksCellMeasure)
      (univ.pi (permittedCell a u)) = conditionedOffCells a u := by
  let (e : OffDiagonal n) : IsProbabilityMeasure (cond marksCellMeasure (permittedCell a u e)) :=
    cond_isProbabilityMeasure (hpos e)
  symm
  refine Measure.pi_eq fun A hA ↦ ?_
  rw [cond_apply' (MeasurableSet.univ_pi hA), ← Set.pi_inter_distrib, Measure.pi_pi, Measure.pi_pi]
  rw [ENNReal.prod_inv_distrib, ← Finset.prod_mul_distrib]
  · exact Finset.prod_congr rfl fun i _ ↦ (cond_apply' (hA i) marksCellMeasure).symm
  · intro i _ j _ _
    exact Or.inl (hpos i)

/-- Off-diagonal rectangle counts concentrate conditional on the diagonal and stability. -/
theorem conditionedOffCells_upper_tail {n : ℕ} {a s t M d : ℝ} (ha : a ∈ Icc 0 1)
    (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (u : Fin n → MarksCell)
    (hpos : ∀ e : OffDiagonal n, marksCellMeasure (permittedCell a u e) ≠ 0)
    (hM : 0 < M) (hd : 0 ≤ d) (hdM : d ≤ 2 * M)
    (hmean : (∑ e : OffDiagonal n,
      cellProbability s t (a * (u e.val.1).1.val) (a * (u e.val.2).2.val)) ≤ M) :
    (conditionedOffCells a u).real
      {v | (∑ e : OffDiagonal n,
        cellProbability s t (a * (u e.val.1).1.val) (a * (u e.val.2).2.val)) + d ≤
          (∑ e : OffDiagonal n, (markTest s t).indicator (1 : MarksCell → ℝ) (v e))} ≤
      Real.exp (-(d ^ 2 / (4 * M))) := by
  let ν (e : OffDiagonal n) := cond marksCellMeasure (permittedCell a u e)
  let (e : OffDiagonal n) : IsProbabilityMeasure (ν e) := cond_isProbabilityMeasure (hpos e)
  let f : MarksCell → ℝ := (markTest s t).indicator 1
  let X (e : OffDiagonal n) (v : OffDiagonal n → MarksCell) := f (v e)
  have hf : Measurable f := measurable_one.indicator (measurableSet_markTest s t)
  have hi : iIndepFun X (Measure.pi ν) :=
    (iIndepFun_pi (μ := ν) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)).comp
      (fun _ ↦ f) (fun _ ↦ hf)
  have hm (e : OffDiagonal n) : Measurable (X e) := hf.comp (measurable_pi_apply e)
  have hb (i : OffDiagonal n) (v : OffDiagonal n → MarksCell) : X i v ∈ Icc (0 : ℝ) 1 := by
    rcases em (v i ∈ markTest s t) with h | h <;> simp [X, f, h]
  have he (e : OffDiagonal n) : ∫ v, X e v ∂Measure.pi ν =
      cellProbability s t (a * (u e.val.1).1.val) (a * (u e.val.2).2.val) := by
    have hmap := integral_map (μ := Measure.pi ν) (measurable_pi_apply e).aemeasurable
      (f := f) hf.aestronglyMeasurable
    rw [(measurePreserving_eval ν e).map_eq] at hmap
    change ∫ v, f (v e) ∂Measure.pi ν = _
    rw [← hmap]
    simp only [f, integral_indicator_one (measurableSet_markTest s t)]
    exact measureReal_cond_markTest ha hs ht u e
  simpa only [he, X, f, conditionedOffCells, ν] using measureReal_sum_ge_mean_add hi hm hb hM
    (by simpa only [he] using hmean) hd hdM

end MarketFirstBridge.StableCountSeparation
