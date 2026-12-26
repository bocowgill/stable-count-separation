/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.StableCountDetector
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Passing from finite rectangle bounds to the logarithmic separation rate -/

@[expose] public section

namespace MarketFirstBridge.StableCountSeparation

open MeasureTheory Filter Set SwitchingCostMatching
open scoped ENNReal Topology

/-- The cutoff for a rectangle deficit, before rounding to the grid. -/
noncomputable def detectorCutoff (θ : ℝ) (n : ℕ) : ℝ := θ * n * switchingCost n

theorem tendsto_switchingCost : Tendsto switchingCost atTop (𝓝 0) := by
  have h := Asymptotics.IsLittleO.tendsto_div_nhds_zero
    (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ)))
  have h := (h.comp (tendsto_natCast_atTop_atTop (R := ℝ))).div_const 6
  change Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (6 * Real.sqrt (n : ℝ))) atTop (𝓝 0)
  simpa only [Function.comp_def, Pi.div_apply, ← Real.sqrt_eq_rpow, div_div,
    mul_comm _ (6 : ℝ), zero_div] using h

/-- The detector's ordinary false positive probability is exponentially small in ((log n)^2)
at any positive constant multiple of the prescribed cutoff. -/
theorem eventually_ordinary_detector_bound {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ n : ℕ in atTop, profileMeasureWithWorkers n n (detector n (detectorCutoff θ n)) ≤
      ENNReal.ofReal (Real.exp (-(θ ^ 2 / 576) * Real.log (n : ℝ) ^ 2)) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc0 : Tendsto (fun n ↦ θ * switchingCost n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_switchingCost.const_mul θ
  have hsmall := hc0.eventually_le_const (by norm_num : 0 < (4 : ℝ))
  have hlarge := hlog.eventually_ge_atTop (8 / (θ ^ 2 / 576))
  filter_upwards [eventually_ge_atTop (2 : ℕ), hsmall, hlarge] with n hn hnsmall hnlarge
  have hn' : 0 < n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcost := switchingCost_nonneg hn
  have hd₀ : 0 ≤ detectorCutoff θ n := by unfold detectorCutoff; positivity
  have hd₁ : detectorCutoff θ n ≤ 4 * n := by
    unfold detectorCutoff
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hnsmall (Nat.cast_nonneg _)
  refine (ordinary_detector_bound hn' hd₀ hd₁).trans ?_
  have hnorm : detectorCutoff θ n ^ 2 / (8 * (n : ℝ)) =
      θ ^ 2 / 288 * Real.log (n : ℝ) ^ 2 := by
    have hs := Real.sq_sqrt (Nat.cast_nonneg n)
    have hnr : 0 < (n : ℝ) := by exact_mod_cast hn'
    have hs' : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnr
    unfold detectorCutoff switchingCost
    rw [← mul_div_assoc, div_pow]
    simp only [mul_pow, hs]
    field_simp
    ring
  rw [hnorm]
  have hpoly : (((n ^ 3 + 1) ^ 2 : ℕ) : ℝ) ≤ Real.exp (8 * Real.log (n : ℝ)) := by
    have hp : 0 < (n : ℝ) := by linarith
    rw [show Real.exp (8 * Real.log (n : ℝ)) = (n : ℝ) ^ 8 by
      rw [← Real.exp_log hp, ← Real.exp_natCast_mul]; simp [Real.log_exp],
      Nat.cast_pow, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
      show (8 : ℕ) = 4 * 2 by rfl, pow_mul]
    apply pow_le_pow_left₀ (by positivity) _ 2
    have hpow : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    calc
      (n : ℝ) ^ 3 + 1 ≤ (n : ℝ) ^ 3 + (n : ℝ) ^ 3 := add_le_add_right hpow _
      _ = (n : ℝ) ^ 3 * 2 := by ring
      _ ≤ (n : ℝ) ^ 3 * n := mul_le_mul_of_nonneg_left hnR (by positivity)
      _ = (n : ℝ) ^ 4 := by ring
  have hlog₀ : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hlogbig : 8 ≤ θ ^ 2 / 576 * Real.log (n : ℝ) :=
    (div_le_iff₀ (by positivity)).mp hnlarge |>.trans_eq (mul_comm _ _)
  calc
    _ ≤ ENNReal.ofReal (Real.exp (8 * Real.log (n : ℝ))) *
        ENNReal.ofReal (Real.exp (-(θ ^ 2 / 288 * Real.log (n : ℝ) ^ 2))) :=
      mul_le_mul_left (a := _) (by exact_mod_cast (ENNReal.ofReal_le_ofReal hpoly))
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hlogbig hlog₀]

/-- The remaining planted-market input, measured with the same detector and cost in the
actual balanced market. -/
def PlantedDetectorEstimate : Prop :=
  ∃ θ c : ℝ, 0 < θ ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    countWeightedMarket n (switchingCost n) (detector n (detectorCutoff θ n))ᶜ ≤
      ENNReal.ofReal (Real.exp (-c * Real.log (n : ℝ) ^ 2))

/-- The ordinary detector bound and a matching planted bound imply separation of the laws. -/
theorem quantitativeSeparation_of_plantedDetectorEstimate (h : PlantedDetectorEstimate) :
    QuantitativeSeparation := by
  obtain ⟨θ, c, hθ, hc, he⟩ := h
  let k := min (θ ^ 2 / 576) c
  have hk : 0 < k := lt_min (by positivity) hc
  refine ⟨k / 2, half_pos hk, ?_⟩
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge := hlog.eventually_ge_atTop (max 1 (2 / k))
  filter_upwards [eventually_ordinary_detector_bound hθ, he, hlarge] with n hn hp hbig
  refine ⟨detector n (detectorCutoff θ n), measurableSet_detector _ _, (add_le_add hn hp).trans ?_⟩
  let L := Real.log (n : ℝ)
  have hb : 2 ≤ k * L := by
    have h := (div_le_iff₀ hk).mp ((le_max_right (1 : ℝ) (2 / k)).trans hbig)
    simpa only [mul_comm] using h
  have hL : 1 ≤ L := (le_max_left _ _).trans hbig
  have hθk : k ≤ θ ^ 2 / 576 := min_le_left _ _
  have hck : k ≤ c := min_le_right _ _
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-k * L ^ 2)) + ENNReal.ofReal (Real.exp (-k * L ^ 2)) := by
      gcongr
    _ = ENNReal.ofReal (2 * Real.exp (-k * L ^ 2)) := by
      rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), two_mul]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ Real.exp 1 * Real.exp (-k * L ^ 2) := by
          exact mul_le_mul_of_nonneg_right (by have H := Real.add_one_le_exp (1 : ℝ); linarith)
            (Real.exp_nonneg _)
        _ ≤ _ := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ L by linarith)]

end MarketFirstBridge.StableCountSeparation
