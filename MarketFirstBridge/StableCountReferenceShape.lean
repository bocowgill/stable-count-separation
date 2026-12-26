/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.StableCountGoodShape
public import MarketFirstBridge.StableCountNormalizer

/-! # Probability bounds for assigned shapes under the independent exponential reference -/

@[expose] public section

namespace MarketFirstBridge.StableCountSeparation

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

private theorem expMeasure_real_Iic {a : ℝ} (ha : 0 ≤ a) :
    (expMeasure 1).real (Iic a) = 1 - Real.exp (-a) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [← cdf_eq_real, cdf_expMeasure_eq zero_lt_one, ite_eq_left ha, one_mul]

/-- The joint empirical cutoff fraction concentrates under a pair of independent arrays. -/
theorem referencePair_average_deviation {n : ℕ} (hn : 0 < n) {a h : ℝ}
    (ha : 0 ≤ a) (hh : h ∈ Icc 0 1) :
    ((referenceVector n).prod (referenceVector n)).real
      {z | h < |pairAverage a z - pairCDF a|} ≤ 2 * Real.exp (-(n : ℝ) * h ^ 2 / 4) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ := (expMeasure 1).prod (expMeasure 1)
  let A := Iic a ×ˢ Iic a
  let f : ℝ × ℝ → ℝ := A.indicator 1
  have hA : MeasurableSet A := measurableSet_Iic.prod measurableSet_Iic
  have hf : Measurable f := measurable_one.indicator hA
  have hz (x : ℝ × ℝ) : f x ∈ Icc (0 : ℝ) 1 := by by_cases h : x ∈ A <;> simp [f, h]
  have he : (∫ x, f x ∂μ) = pairCDF a := by
    unfold f
    rw [integral_indicator_one hA]
    change ((expMeasure 1).prod (expMeasure 1)).real A = _
    rw [show A = Iic a ×ˢ Iic a from rfl, measureReal_prod_prod, expMeasure_real_Iic ha,
      pairCDF, sq]
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have hep : MeasurePreserving e (Measure.pi fun _ : Fin n ↦ μ)
      ((referenceVector n).prod (referenceVector n)) :=
    measurePreserving_arrowProdEquivProdArrow _ _ _ _ _
  have hS : MeasurableSet {z : AssignedPair n | h < |pairAverage a z - pairCDF a|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((measurable_pairAverage n a).sub_const _))
  rw [measureReal_def, ← hep.measure_preimage hS.nullMeasurableSet, ← measureReal_def]
  have h' := measureReal_product_mean_deviation μ hf hz hn hh.1 hh.2
  rw [he] at h'
  convert h' using 2
  ext v
  change h < |(∑ i, (if (v i).1 ≤ a ∧ (v i).2 ≤ a then (1 : ℝ) else 0)) / n - pairCDF a| ↔
    h < |(∑ i, f (v i)) / n - pairCDF a|
  simp only [f, A, Set.indicator_apply, Set.mem_prod, Set.mem_Iic, Pi.one_apply]

private theorem referenceVector_bad_mean {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : h ∈ Icc 0 1) :
    (referenceVector n).real {v | h < |(∑ i, v i) / n - 1|} ≤
      2 * Real.exp (-(n : ℝ) * h ^ 2 / 8) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hU, hD⟩ := referenceVector_sum_chernoff n hh.1 hh.2
  have hsub : {v : AssignedVector n | h < |(∑ i, v i) / n - 1|} ⊆
      {v | (n : ℝ) + n * h ≤ ∑ i, v i} ∪ {v | (∑ i, v i) ≤ (n : ℝ) - n * h} := by
    intro v hv
    rcases lt_abs.mp (show h < |(∑ i, v i) / n - 1| from hv) with hp | hp
    · left
      change (n : ℝ) + n * _ ≤ ∑ i, v i
      have hh : 1 + h < (∑ i, v i) / n := by linarith
      nlinarith [(lt_div_iff₀ hn').mp hh]
    · right
      change (∑ i, v i) ≤ (n : ℝ) - n * _
      have hh : (∑ i, v i) / n < 1 - h := by linarith
      nlinarith [(div_lt_iff₀ hn').mp hh]
  have hu := (measureReal_mono (μ := referenceVector n) hsub).trans (measureReal_union_le _ _)
  linarith [hu.trans (add_le_add hU hD)]

private theorem bad_side_bound {n : ℕ} (hn : 0 < n) {h L : ℝ}
    (hh : h ∈ Icc 0 1) (hL : 0 ≤ L) :
    (referenceVector n).real
      ({v | ∃ i, L < v i} ∪ ({v | h < |(∑ i, v i) / n - 1|} ∪
        {v | h < |clipAverage v - clipMean|})) ≤
      (n : ℝ) * Real.exp (-L) + 4 * Real.exp (-(n : ℝ) * h ^ 2 / 8) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hm := referenceVector_bad_mean hn hh
  have hv := measureReal_product_mean_deviation (expMeasure 1) measurable_clippedScore
    clippedScore_mem_Icc hn hh.1 hh.2
  have hv' : (referenceVector n).real {v | h < |clipAverage v - clipMean|} ≤
      2 * Real.exp (-(n : ℝ) * h ^ 2 / 8) := by
    have he : 1 - Real.exp (-1) = clipMean := rfl
    rw [integral_clippedScore, he] at hv
    refine hv.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg h)]
  have hmax := referenceVector_real_exists_gt_le n hL
  have hu := (measureReal_union_le (μ := referenceVector n) _ _).trans
    (add_le_add hmax ((measureReal_union_le _ _).trans (add_le_add hm hv')))
  linarith [hu]

/-- The tilted reference misses the good assigned shape with exponentially small probability. -/
theorem reference_badShape_bound {n : ℕ} (hn : 0 < n) {a h L : ℝ}
    (ha : a ∈ Icc 0 1) (hh : h ∈ Icc 0 (1 / 2)) (hL : 0 ≤ L) :
    ((referenceVector n).prod (referenceVector n)).real (referenceShape ⁻¹' (goodShape n a h L)ᶜ)
      ≤ 2 * (n : ℝ) * Real.exp (-L) + 10 * Real.exp (-(n : ℝ) * h ^ 2 / 8) := by
  let Q := (referenceVector n).prod (referenceVector n)
  let B : Set (AssignedVector n) :=
    {v | ∃ i, L < v i} ∪ ({v | h < |(∑ i, v i) / n - 1|} ∪
      {v | h < |clipAverage v - clipMean|})
  let P : Set (AssignedPair n) :=
    {z | h < |pairAverage (a * (1 + h)) z - pairCDF (a * (1 + h))|}
  have hh' : h ∈ Icc (0 : ℝ) 1 := ⟨hh.1, by linarith [hh.2]⟩
  have hB := bad_side_bound hn hh' hL
  have hP := referencePair_average_deviation (a := a * (1 + h)) hn
    (mul_nonneg ha.1 (by have hh₀ := hh.1; linarith)) hh'
  have hP' : Q.real P ≤ 2 * Real.exp (-(n : ℝ) * h ^ 2 / 8) := by
    refine hP.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg h)]
  have hnonneg : ∀ᵐ z ∂Q, (∀ i, 0 ≤ z.1 i) ∧ ∀ i, 0 ≤ z.2 i :=
    ((measurePreserving_fst (ν := referenceVector n)).quasiMeasurePreserving.ae
      (referenceVector_nonneg_ae n)).and
      ((measurePreserving_snd (μ := referenceVector n)).quasiMeasurePreserving.ae
        (referenceVector_nonneg_ae n))
  have hsub : ∀ᵐ z ∂Q, z ∈ referenceShape ⁻¹' (goodShape n a h L)ᶜ →
      z ∈ (B ×ˢ univ) ∪ ((univ ×ˢ B) ∪ P) := by
    filter_upwards [hnonneg] with z hz hbad
    by_contra hc
    have hx : z.1 ∉ B := fun h ↦ hc (Or.inl ⟨h, mem_univ _⟩)
    have hy : z.2 ∉ B := fun h ↦ hc (Or.inr (Or.inl ⟨mem_univ _, h⟩))
    have hp : z ∉ P := fun h ↦ hc (Or.inr (Or.inr h))
    apply hbad
    apply referenceShape_mem_goodShape hn ha hh
    · exact fun i ↦ ⟨hz.1 i, le_of_not_gt fun h ↦ hx (Or.inl ⟨i, h⟩)⟩
    · exact fun i ↦ ⟨hz.2 i, le_of_not_gt fun h ↦ hy (Or.inl ⟨i, h⟩)⟩
    · exact le_of_not_gt fun h ↦ hx (Or.inr (Or.inl h))
    · exact le_of_not_gt fun h ↦ hy (Or.inr (Or.inl h))
    · have h : |clipAverage z.1 - clipMean| ≤ h :=
        le_of_not_gt fun h ↦ hx (Or.inr (Or.inr h))
      linarith [(abs_le.mp h).1]
    · have h : |clipAverage z.2 - clipMean| ≤ h :=
        le_of_not_gt fun h ↦ hy (Or.inr (Or.inr h))
      linarith [(abs_le.mp h).1]
    · have h : |pairAverage (a * (1 + h)) z - pairCDF (a * (1 + h))| ≤ h := le_of_not_gt hp
      linarith [(abs_le.mp h).2]
  have hbound : Q.real (referenceShape ⁻¹' (goodShape n a h L)ᶜ) ≤
      Q.real ((B ×ˢ univ) ∪ ((univ ×ˢ B) ∪ P)) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have hBl : Q.real (B ×ˢ univ) = (referenceVector n).real B := by
    simp [Q, measureReal_prod_prod]
  have hBr : Q.real (univ ×ˢ B) = (referenceVector n).real B := by
    simp [Q, measureReal_prod_prod]
  have hsum := (hbound.trans (measureReal_union_le _ _)).trans
    (add_le_add (le_refl _) (measureReal_union_le _ _))
  rw [hBl, hBr] at hsum
  linarith [hsum.trans (add_le_add hB (add_le_add hB hP'))]

end MarketFirstBridge.StableCountSeparation
