/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

/-!
# Concentration for independent bounded observations

A bound in terms of the sum of the means gives the required deviation estimate even for
a sum of many rare indicators.
-/

@[expose] public section

namespace MarketFirstBridge.StableCountSeparation

open MeasureTheory ProbabilityTheory Set

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
variable [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}

private theorem integrable_exp_mul_bounded {f : Ω → ℝ}
    (hf : Measurable f) (hb : ∀ x, f x ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    Integrable (fun x ↦ Real.exp (t * f x)) μ := by
  apply Integrable.mono' (integrable_const (Real.exp |t|)) (by fun_prop)
  exact ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ |t * f x| := le_abs_self _
      _ = |t| * f x := by rw [abs_mul, abs_of_nonneg (hb x).1]
      _ ≤ |t| := mul_le_of_le_one_right (abs_nonneg t) (hb x).2

private theorem mgf_bounded {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ x, f x ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : |t| ≤ 1) :
    mgf f μ t ≤ Real.exp ((t + t ^ 2) * ∫ x, f x ∂μ) := by
  have hi : Integrable f μ := (memLp_top_of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by simpa [Real.norm_of_nonneg (hb x).1] using (hb x).2)).integrable
      (by simp)
  have hpoint x : Real.exp (t * f x) ≤ 1 + (t + t ^ 2) * f x := by
    have habs : |t * f x| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (hb x).1]
      exact (mul_le_of_le_one_right (abs_nonneg t) (hb x).2).trans ht
    have hs := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le habs)).2
    have hsq : (t * f x) ^ 2 ≤ t ^ 2 * f x := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith [(hb x).1, (hb x).2, mul_nonneg (hb x).1 (sub_nonneg.mpr (hb x).2)]
    linarith
  calc
    mgf f μ t ≤ ∫ x, (1 + (t + t ^ 2) * f x) ∂μ :=
      integral_mono (integrable_exp_mul_bounded hf hb t)
        ((integrable_const _).add (hi.const_mul _)) hpoint
    _ = 1 + (t + t ^ 2) * ∫ x, f x ∂μ := by
      rw [integral_add (integrable_const _) (hi.const_mul _), integral_const, integral_const_mul]
      simp
    _ ≤ _ := by
      simpa only [add_comm] using (Real.add_one_le_exp ((t + t ^ 2) * ∫ x, f x ∂μ))

private theorem mgf_sum_bounded (hX : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (hb : ∀ i x, X i x ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : |t| ≤ 1) :
    mgf (∑ i, X i) μ t ≤ Real.exp ((t + t ^ 2) * ∑ i, ∫ x, X i x ∂μ) := by
  rw [hX.mgf_sum hm]
  calc
    _ ≤ ∏ i, Real.exp ((t + t ^ 2) * ∫ x, X i x ∂μ) := by
      exact Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) (fun i _ ↦ mgf_bounded (hm i) (hb i) ht)
    _ = _ := by rw [← Real.exp_sum, Finset.mul_sum]

/-- An upper-tail bound with the sum of the means replaced by any upper bound (M).
The cutoff itself uses the true sum of the means. -/
theorem measureReal_sum_ge_mean_add (hX : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (hb : ∀ i x, X i x ∈ Icc (0 : ℝ) 1) {M d : ℝ}
    (hM : 0 < M) (hmM : (∑ i, ∫ x, X i x ∂μ) ≤ M)
    (hd : 0 ≤ d) (hdM : d ≤ 2 * M) :
    μ.real {x | (∑ i, ∫ y, X i y ∂μ) + d ≤ ∑ i, X i x} ≤ Real.exp (-(d ^ 2 / (4 * M))) := by
  let t := d / (2 * M)
  have ht₀ : 0 ≤ t := div_nonneg hd (by positivity)
  have ht₁ : |t| ≤ 1 := by
    rw [abs_of_nonneg ht₀]
    exact (div_le_one (by positivity)).mpr hdM
  have h := measure_ge_le_exp_mul_mgf (X := ∑ i, X i) (μ := μ)
    ((∑ i, ∫ x, X i x ∂μ) + d) ht₀
    (hX.integrable_exp_mul_sum hm (fun i _ ↦ integrable_exp_mul_bounded (hm i) (hb i) t))
  simp only [Finset.sum_apply] at h
  refine h.trans ?_
  calc
    _ ≤ Real.exp (-t * ((∑ i, ∫ x, X i x ∂μ) + d)) *
          Real.exp ((t + t ^ 2) * ∑ i, ∫ x, X i x ∂μ) :=
      mul_le_mul_of_nonneg_left (mgf_sum_bounded hX hm hb ht₁) (Real.exp_nonneg _)
    _ = Real.exp (-t * d + t ^ 2 * ∑ i, ∫ x, X i x ∂μ) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(d ^ 2 / (4 * M))) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ -t * d + t ^ 2 * M :=
          add_le_add_right (mul_le_mul_of_nonneg_left hmM (sq_nonneg _)) _
        _ = _ := by dsimp [t]; field_simp; ring

/-- The analogous lower-tail bound, with the same variance parameter. -/
theorem measureReal_sum_le_mean_sub (hX : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (hb : ∀ i x, X i x ∈ Icc (0 : ℝ) 1) {M d : ℝ}
    (hM : 0 < M) (hmM : (∑ i, ∫ x, X i x ∂μ) ≤ M)
    (hd : 0 ≤ d) (hdM : d ≤ 2 * M) :
    μ.real {x | (∑ i, X i x) ≤ (∑ i, ∫ y, X i y ∂μ) - d} ≤
      Real.exp (-(d ^ 2 / (4 * M))) := by
  let t := -d / (2 * M)
  have ht₀ : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (by positivity)
  have ht₁ : |t| ≤ 1 := by
    rw [abs_of_nonpos ht₀]
    change -(-d / (2 * M)) ≤ 1
    rw [neg_div, neg_neg]
    exact (div_le_one (by positivity)).mpr hdM
  have h := measure_le_le_exp_mul_mgf (X := ∑ i, X i) (μ := μ)
    ((∑ i, ∫ x, X i x ∂μ) - d) ht₀
    (hX.integrable_exp_mul_sum hm (fun i _ ↦ integrable_exp_mul_bounded (hm i) (hb i) t))
  simp only [Finset.sum_apply] at h
  refine h.trans ?_
  calc
    _ ≤ Real.exp (-t * ((∑ i, ∫ x, X i x ∂μ) - d)) *
          Real.exp ((t + t ^ 2) * ∑ i, ∫ x, X i x ∂μ) :=
      mul_le_mul_of_nonneg_left (mgf_sum_bounded hX hm hb ht₁) (Real.exp_nonneg _)
    _ = Real.exp (t * d + t ^ 2 * ∑ i, ∫ x, X i x ∂μ) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(d ^ 2 / (4 * M))) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ t * d + t ^ 2 * M :=
          add_le_add_right (mul_le_mul_of_nonneg_left hmM (sq_nonneg _)) _
        _ = _ := by dsimp [t]; field_simp; ring

end MarketFirstBridge.StableCountSeparation
