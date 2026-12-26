/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.StableCountPlantedDetector

/-! # Quantitative separation of ordinary and count-weighted stable markets -/

@[expose] public section

namespace MarketFirstBridge.StableCountSeparation

open MeasureTheory ProbabilityTheory Set SwitchingCostMatching TargetFour Filter
open scoped ENNReal Topology

private theorem ae_stableMarkEvent (n : ℕ) (ε : ℝ) :
    (profileUniformMarks ⁻¹' stableMarkEvent n (Real.exp (-ε))) =ᵐ[profileMeasureWithWorkers n n]
      fixedStableEvent (Equiv.refl (Fin n)) ε := by
  filter_upwards [ae_marksStable_profileUniformMarks_iff n n ε] with p hp
  exact hp (diagonal n)

private theorem stableMarkEvent_measurable (n : ℕ) (a : ℝ) :
    MeasurableSet (stableMarkEvent n a) := by
  unfold stableMarkEvent MarksStable
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  by_cases hij : j = i
  · simp [hij]
  · have hx : MeasurableSet {p : MarksProfile n n | (p i j).1.val < a * (p i i).1.val} :=
      measurableSet_lt (by fun_prop) (by fun_prop)
    have hy : MeasurableSet {p : MarksProfile n n | (p i j).2.val < a * (p j j).2.val} :=
      measurableSet_lt (by fun_prop) (by fun_prop)
    convert (hx.inter hy).compl using 1
    ext p
    simp [hij, imp_iff_not_or]

private theorem countWeighted_detector_compl_le_of_marks {n : ℕ} {ε d : ℝ}
    (hε : 0 ≤ ε) (b : ℝ≥0∞)
    (h : marksProfileMeasure n n
          {p | p ∈ (detectorMarks n d)ᶜ ∧ p ∈ stableMarkEvent n (Real.exp (-ε))} ≤
      b * marksProfileMeasure n n (stableMarkEvent n (Real.exp (-ε)))) :
    countWeightedMarket n ε (detector n d)ᶜ ≤ b := by
  let P := profileMeasureWithWorkers n n
  let D := fixedStableEvent (Equiv.refl (Fin n)) ε
  let S := stableMarkEvent n (Real.exp (-ε))
  let E := detectorMarks n d
  have hD : P D ≠ 0 := by
    intro hz
    have hpos := diagonalStableEvent_probability_pos n hε
    change 0 < (P D).toReal at hpos
    simp [hz] at hpos
  have hmap := measurePreserving_profileUniformMarks n n
  have hstable : marksProfileMeasure n n S = P D := by
    rw [← hmap.measure_preimage (stableMarkEvent_measurable n _).nullMeasurableSet]
    exact measure_congr (ae_stableMarkEvent n ε)
  have heq : marksProfileMeasure n n (Eᶜ ∩ S) = P ((detector n d)ᶜ ∩ D) := by
    rw [← hmap.measure_preimage ((measurableSet_detectorMarks n d).compl.inter
      (stableMarkEvent_measurable n _)).nullMeasurableSet, preimage_inter]
    apply measure_congr
    filter_upwards [ae_stableMarkEvent n ε] with p hp
    change (p ∈ (detector n d)ᶜ ∧ p ∈ profileUniformMarks ⁻¹' S) ↔
      (p ∈ (detector n d)ᶜ ∧ p ∈ D)
    exact and_congr_right fun _ ↦ hp
  rw [countWeightedMarket_eq_diagonal_conditioned hε (measurableSet_detector n d).compl
    (fun M ↦ by rw [preimage_compl, preimage_workerProfileEquiv_detector M d])]
  apply (ENNReal.div_le_iff hD (measure_ne_top P D)).mpr
  rw [← heq, ← hstable]
  exact h

private theorem eventually_poly_absorbed {c C : ℝ} (hc : 0 < c) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ k * Real.exp (-c * Real.log (n : ℝ) ^ 2) ≤
      Real.exp (-(c / 2) * Real.log (n : ℝ) ^ 2) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), hcast.eventually_ge_atTop C,
    hlog.eventually_ge_atTop (2 * ((k : ℝ) + 1) / c)] with n hn hnC hnL
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  calc
    _ ≤ (n : ℝ) ^ (k + 1) * Real.exp (-c * Real.log (n : ℝ) ^ 2) := by
      gcongr
      rw [pow_succ, mul_comm]
      gcongr
    _ = Real.exp ((((k : ℕ) + 1 : ℕ) : ℝ) * Real.log (n : ℝ) -
        c * Real.log (n : ℝ) ^ 2) := by
      rw [Real.exp_sub, Real.exp_natCast_mul, Real.exp_log hn',
        show -c * Real.log (n : ℝ) ^ 2 = -(c * Real.log (n : ℝ) ^ 2) by ring,
        Real.exp_neg, div_eq_mul_inv]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hl := (div_le_iff₀ hc).mp hnL
      have hp := mul_le_mul_of_nonneg_right hl hL
      push_cast
      nlinarith

private theorem eventually_log_pow_budget :
    ∀ᶠ n : ℕ in atTop, 16 * Real.log (n : ℝ) ^ 4 ≤ n := by
  have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht' : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ 4 / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ht
  filter_upwards [eventually_ge_atTop (1 : ℕ), ht'.eventually_le_const
    (show (0 : ℝ) < 1 / 16 by norm_num)] with n hn h
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  nlinarith [(div_le_iff₀ hn').mp h]

private theorem eventually_cost_budget (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C ≤ n * switchingCost n := by
  have ht : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (36 : ℕ), ht.eventually_ge_atTop C] with n hn h
  have hn' : (36 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hq := Real.sq_sqrt (Nat.cast_nonneg n)
  have hfac : 6 * Real.sqrt (n : ℝ) ≤ n := by
    have hh : 6 ≤ Real.sqrt (n : ℝ) := by
      by_contra! hh
      nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < 6 + Real.sqrt (n : ℝ) by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hh hp.le]
  refine h.trans ?_
  unfold switchingCost
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  simpa [mul_comm] using mul_le_mul_of_nonneg_right hfac
    (Real.log_nonneg (show (1 : ℝ) ≤ n by linarith))

set_option maxHeartbeats 500000 in
/-- Under count weighting, the profile detector fails with probability exponentially small
in the squared logarithm of the number of firms. -/
theorem plantedDetectorEstimate : PlantedDetectorEstimate := by
  let q := deficitCoefficient
  have hq : 0 < q := deficitCoefficient_pos
  have hq₁ : q ≤ 1 := by
    unfold q deficitCoefficient
    have he : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hm : clipMean ≤ 1 := by unfold clipMean; linarith [Real.exp_nonneg (-1)]
    have hm0 : 0 ≤ clipMean := by unfold clipMean; linarith
    nlinarith [mul_le_mul he hm hm0 (show 0 ≤ (1 : ℝ) by norm_num)]
  let c := min 1 (q ^ 2 / 2880000)
  have hc : 0 < c := lt_min zero_lt_one (by positivity)
  let K : ℝ := 4 * Real.exp (768 + 17 / 8)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨q / 8, c / 2, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_stable_assigned_shape_le,
    eventually_log_pow_budget, eventually_cost_budget (40 / q),
    tendsto_switchingCost.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_poly_absorbed (C := 24 * K + 1) hc 3]
    with n hn hshape hpow hbudget hε₁ habs
  let ε := switchingCost n
  let a := Real.exp (-ε)
  let h := q * ε / 100
  let d := detectorCutoff (q / 8) n
  let ℓ := Real.log (n : ℝ)
  let L := ℓ ^ 2
  let D := stableMarkEvent n a
  let Good := goodShape n a h L
  have hnNat : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnNat
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hε : 0 < ε :=
    div_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega))) (by positivity)
  have ha : a ∈ Ioo 0 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  have ha₂ : 1 / 2 ≤ a := by
    have he := Real.add_one_le_exp (-ε)
    change ε ≤ 1 / 2 at hε₁
    dsimp [a]
    linarith
  have hh : h ∈ Icc 0 (1 / 6) := by
    refine ⟨by positivity, ?_⟩
    change ε ≤ 1 / 2 at hε₁
    unfold h
    nlinarith [mul_le_mul_of_nonneg_right hq₁ hε.le]
  have hd : 0 ≤ d := by unfold d detectorCutoff; positivity
  have hd₄ : d ≤ 4 * n := by
    change ε ≤ 1 / 2 at hε₁
    unfold d detectorCutoff
    change q / 8 * n * ε ≤ 4 * n
    have he := mul_le_mul hq₁ hε₁ hε.le (show 0 ≤ (1 : ℝ) by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right he hnR.le]
  have hgap := pairCDF_deficit (ε := ε) ⟨hε.le, by linarith⟩
  have hmarg : d + 2 / n + d + 8 ≤ (n : ℝ) * (clipMean ^ 2 - pairCDF a - 10 * h) := by
    have hbig : 40 ≤ (n : ℝ) * ε * q := (div_le_iff₀ hq).mp hbudget
    have hsmall : 2 / (n : ℝ) ≤ 2 := (div_le_iff₀ hnR).mpr (by linarith)
    have hg := mul_le_mul_of_nonneg_left hgap hnR.le
    change (n : ℝ) * (deficitCoefficient * ε) ≤ (n : ℝ) * (clipMean ^ 2 - pairCDF a) at hg
    change q / 8 * n * ε + 2 / n + q / 8 * n * ε + 8 ≤
      (n : ℝ) * (clipMean ^ 2 - pairCDF a - 10 * (q * ε / 100))
    change deficitCoefficient * ε ≤ _ at hgap
    dsimp [q] at hbig ⊢
    nlinarith
  have hgrid : 16 * L ^ 2 ≤ n := by unfold L ℓ; rw [← pow_mul]; exact hpow
  have hdet := diagonal_detector_failure_le hnNat ha hh (sq_nonneg ℓ) hgrid hd hd hd₄ hmarg
  have hbad := hshape a ha₂ ha.2 Goodᶜ (measurableSet_goodShape n a h L).compl
  have hr := reference_badShape_bound hnNat (show a ∈ Icc 0 1 from ⟨ha.1.le, ha.2.le⟩)
    (show h ∈ Icc 0 (1 / 2) from ⟨hh.1, by linarith [hh.2]⟩) (sq_nonneg ℓ)
  have hnε : (n : ℝ) * ε ^ 2 = ℓ ^ 2 / 36 := by
    have hs := Real.sq_sqrt (Nat.cast_nonneg n)
    unfold ε switchingCost ℓ
    simp only [div_pow, mul_pow, hs]
    field_simp
    norm_num
  have hrate₁ : Real.exp (-(n : ℝ) * h ^ 2 / 8) ≤ Real.exp (-c * ℓ ^ 2) := by
    apply Real.exp_le_exp.mpr
    have h₁ : c ≤ q ^ 2 / 2880000 := min_le_right _ _
    unfold h
    rw [div_pow, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg ℓ), congrArg (fun z : ℝ ↦ q ^ 2 * z) hnε]
  have hrate₂ : Real.exp (-(d ^ 2 / (8 * n))) ≤ Real.exp (-c * ℓ ^ 2) := by
    apply Real.exp_le_exp.mpr
    have he : d ^ 2 / (8 * n) = q ^ 2 / 18432 * ℓ ^ 2 := by
      change (q / 8 * (n : ℝ) * ε) ^ 2 / (8 * n) = _
      have hh : (q / 8 * (n : ℝ) * ε) ^ 2 / (8 * n) = q ^ 2 / 512 * ((n : ℝ) * ε ^ 2) := by
        field_simp
        ring
      rw [hh, hnε]
      ring
    rw [he]
    have hc' : c ≤ q ^ 2 / 18432 := by
      have h₁ : c ≤ q ^ 2 / 2880000 := min_le_right _ _
      nlinarith [sq_nonneg q]
    nlinarith [mul_le_mul_of_nonneg_right hc' (sq_nonneg ℓ)]
  have hrate₃ : Real.exp (-L) ≤ Real.exp (-c * ℓ ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hc' : c ≤ 1 := min_le_left _ _
    dsimp [L]
    nlinarith [mul_le_mul_of_nonneg_right hc' (sq_nonneg ℓ)]
  let P := marksProfileMeasure n n
  let R := ((referenceVector n).prod (referenceVector n)) (referenceShape ⁻¹' Goodᶜ)
  have hR : R ≤ ENNReal.ofReal ((2 * (n : ℝ) + 10) * Real.exp (-c * ℓ ^ 2)) := by
    change R.toReal ≤ _ at hr
    rw [← ENNReal.ofReal_toReal (show R ≠ ∞ from measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    have h₁ := mul_le_mul_of_nonneg_left hrate₃ (show 0 ≤ 2 * (n : ℝ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hrate₁ (show 0 ≤ (10 : ℝ) by norm_num)
    exact hr.trans (by nlinarith only [h₁, h₂])
  have hconst : (((n ^ 2 + 1 : ℕ) : ℝ) * K * (2 * (n : ℝ) + 10) + 1)
      ≤ (24 * K + 1) * (n : ℝ) ^ 3 := by
    push_cast
    have h₁ : (n : ℝ) ^ 2 + 1 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    have h₂ : 2 * (n : ℝ) + 10 ≤ 12 * (n : ℝ) := by linarith
    have h₃ : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1
    have h₄ := mul_le_mul (mul_le_mul_of_nonneg_right h₁ hK) h₂
      (show 0 ≤ 2 * (n : ℝ) + 10 by positivity) (show 0 ≤ 2 * (n : ℝ) ^ 2 * K by positivity)
    nlinarith only [h₃, h₄]
  apply countWeighted_detector_compl_le_of_marks hε.le
  change P {p | p ∈ (detectorMarks n d)ᶜ ∧ p ∈ D} ≤ _
  refine (hdet.trans (add_le_add hbad le_rfl)).trans ?_
  change ((↑(n ^ 2 + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal K * P D * R) +
    P D * ENNReal.ofReal (Real.exp (-(d ^ 2 / (8 * n)))) ≤ _
  calc
    _ = P D *
        ((↑(n ^ 2 + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal K * R +
          ENNReal.ofReal (Real.exp (-(d ^ 2 / (8 * n))))) := by rw [mul_add]; ac_rfl
    _ ≤ P D *
        ((↑(n ^ 2 + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal K *
          ENNReal.ofReal ((2 * (n : ℝ) + 10) * Real.exp (-c * ℓ ^ 2)) +
          ENNReal.ofReal (Real.exp (-c * ℓ ^ 2))) := by
      exact mul_le_mul_right (a := P D) (add_le_add
        (mul_le_mul_right (a := (↑(n ^ 2 + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal K) hR)
        (ENNReal.ofReal_le_ofReal hrate₂))
    _ ≤ ENNReal.ofReal (Real.exp (-(c / 2) * ℓ ^ 2)) * P D := by
      rw [mul_comm (P D), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hK),
        ← ENNReal.ofReal_add (by positivity) (Real.exp_nonneg _)]
      apply mul_le_mul_left (a := P D)
      apply ENNReal.ofReal_le_ofReal
      have hh := mul_le_mul_of_nonneg_right hconst (Real.exp_nonneg (-c * ℓ ^ 2))
      nlinarith [habs]

/-- Ordinary and count-weighted markets can be separated by an event whose two error
probabilities sum to at most \(\exp(-c(\log n)^2)\) for all sufficiently large \(n\). -/
theorem quantitativeStableCountSeparation : QuantitativeSeparation :=
  quantitativeSeparation_of_plantedDetectorEstimate plantedDetectorEstimate

/-- In the ordinary market, the probability that the stable count divided by its expectation
exceeds \(\exp(-c(\log n)^2)\) is at most that same bound, for a positive constant \(c\). -/
theorem quantitativeStableCountTail : QuantitativeCountTail :=
  quantitativeStableCountSeparation.countTail

end MarketFirstBridge.StableCountSeparation
