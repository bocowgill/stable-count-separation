/-
Copyright 2026 The Market First Bridge Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MarketFirstBridge.StableCountEmpirical
public import MarketFirstBridge.StableCountTransport

/-! # Deterministic transfer from reference observations to good assigned shapes -/

@[expose] public section

namespace MarketFirstBridge.StableCountSeparation

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- The expectation of a clipped rate-one exponential score. -/
noncomputable def clipMean : ℝ := 1 - Real.exp (-1)

/-- The joint lower-tail probability for two independent exponential scores. -/
noncomputable def pairCDF (a : ℝ) : ℝ := (1 - Real.exp (-a)) ^ 2

/-- Empirical mean of the clipped scores of one side. -/
noncomputable def clipAverage {n : ℕ} (x : AssignedVector n) : ℝ :=
  (∑ i, clippedScore (x i)) / n

/-- The fraction of paired scores both at most the stated cutoff. -/
noncomputable def pairAverage {n : ℕ} (a : ℝ) (z : AssignedPair n) : ℝ :=
  (∑ i, if z.1 i ≤ a ∧ z.2 i ≤ a then (1 : ℝ) else 0) / n

theorem measurable_clipAverage (n : ℕ) : Measurable (clipAverage (n := n)) := by
  unfold clipAverage
  exact (Finset.measurable_sum _ fun i _ ↦
    measurable_clippedScore.comp (measurable_pi_apply i)).div_const _

theorem measurable_pairAverage (n : ℕ) (a : ℝ) : Measurable (pairAverage (n := n) a) := by
  unfold pairAverage
  have hm (i : Fin n) : Measurable (fun z : AssignedPair n ↦
      if z.1 i ≤ a ∧ z.2 i ≤ a then (1 : ℝ) else 0) := by
    apply Measurable.ite _ measurable_const measurable_const
    exact (measurableSet_le ((measurable_pi_apply i).comp measurable_fst) measurable_const).inter
      (measurableSet_le ((measurable_pi_apply i).comp measurable_snd) measurable_const)
  exact (Finset.measurable_sum _ fun i _ ↦ hm i).div_const _

theorem pairCDF_mono_step {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairCDF b ≤ pairCDF a + 2 * (b - a) := by
  have hb := ha.trans hab
  have hm : Real.exp (-a) - Real.exp (-b) ≤ b - a := by
    have hd : 0 ≤ 1 - Real.exp (-(b - a)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have he : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc
      _ = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        congr 2
        ring
      _ ≤ 1 - Real.exp (-(b - a)) := mul_le_of_le_one_left hd he
      _ ≤ _ := by linarith [Real.add_one_le_exp (-(b - a))]
  have ha' : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hb' : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hd : 0 ≤ Real.exp (-a) - Real.exp (-b) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  unfold pairCDF
  nlinarith [mul_nonneg hd (Real.exp_nonneg (-a)), mul_nonneg hd (Real.exp_nonneg (-b))]

private theorem clippedScore_div_ge {x m h : ℝ}
    (hx : 0 ≤ x) (hm : 0 < m) (hmh : m ≤ 1 + h) (hh : 0 ≤ h) :
    clippedScore x - h ≤ clippedScore (x / m) := by
  have hxm : 0 ≤ x / m := div_nonneg hx hm.le
  unfold clippedScore
  rw [max_eq_right hx, max_eq_right hxm, le_min_iff]
  constructor
  · have hf : min x 1 / (1 + h) ≤ x / m := by
      calc
        _ ≤ x / (1 + h) := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left hx hm hmh
    have he : min x 1 - h ≤ min x 1 / (1 + h) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg hh (sub_nonneg.mpr (min_le_right x (1 : ℝ))), sq_nonneg h]
    exact he.trans hf
  · linarith [min_le_right x (1 : ℝ)]

/-- Good shapes have a controlled product of sums, small maximum normalized marks and
explicit bounds on the three empirical averages used in the mean deficit. -/
def goodShape (n : ℕ) (a h L : ℝ) : Set (ℝ × AssignedPair n) :=
  {z | |z.1 - 1| ≤ 3 * h ∧
    (∀ i, z.2.1 i ≤ 2 * L) ∧ (∀ i, z.2.2 i ≤ 2 * L) ∧
    clipMean - 2 * h ≤ clipAverage z.2.1 ∧ clipMean - 2 * h ≤ clipAverage z.2.2 ∧
    pairAverage a z.2 ≤ pairCDF a + 3 * h}

theorem measurableSet_goodShape (n : ℕ) (a h L : ℝ) : MeasurableSet (goodShape n a h L) := by
  unfold goodShape
  simp only [Set.ofPred_and]
  refine (measurableSet_le (by fun_prop) measurable_const).inter
    (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_
      (MeasurableSet.inter ?_ ?_))))
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (by fun_prop) measurable_const
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (by fun_prop) measurable_const
  · exact measurableSet_le measurable_const ((measurable_clipAverage n).comp
      (measurable_fst.comp measurable_snd))
  · exact measurableSet_le measurable_const ((measurable_clipAverage n).comp
      (measurable_snd.comp measurable_snd))
  · exact measurableSet_le ((measurable_pairAverage n a).comp measurable_snd) measurable_const

/-- Rescaling reference arrays by their means preserves the needed estimates, with explicit
slack for the change in the clipping and indicator thresholds. -/
theorem referenceShape_mem_goodShape {n : ℕ} (hn : 0 < n) {a h L : ℝ}
    (ha : a ∈ Icc 0 1) (hh : h ∈ Icc 0 (1 / 2)) {z : AssignedPair n}
    (hx : ∀ i, z.1 i ∈ Icc 0 L) (hy : ∀ i, z.2 i ∈ Icc 0 L)
    (hmx : |(∑ i, z.1 i) / n - 1| ≤ h) (hmy : |(∑ i, z.2 i) / n - 1| ≤ h)
    (hcx : clipMean - h ≤ clipAverage z.1) (hcy : clipMean - h ≤ clipAverage z.2)
    (hf : pairAverage (a * (1 + h)) z ≤ pairCDF (a * (1 + h)) + h) :
    referenceShape z ∈ goodShape n a h L := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let mx : ℝ := (∑ i, z.1 i) / n
  let my : ℝ := (∑ i, z.2 i) / n
  have hxL : 1 - h ≤ mx := by have := (abs_le.mp hmx).1; dsimp [mx]; linarith
  have hxU : mx ≤ 1 + h := by have := (abs_le.mp hmx).2; dsimp [mx]; linarith
  have hyL : 1 - h ≤ my := by have := (abs_le.mp hmy).1; dsimp [my]; linarith
  have hyU : my ≤ 1 + h := by have := (abs_le.mp hmy).2; dsimp [my]; linarith
  have hxp : 0 < mx := by linarith [hh.2]
  have hyp : 0 < my := by linarith [hh.2]
  have hL : 0 ≤ L := (hx ⟨0, hn⟩).1.trans (hx ⟨0, hn⟩).2
  have hshape : referenceShape z = (mx * my, fun i ↦ z.1 i / mx, fun i ↦ z.2 i / my) := by
    unfold referenceShape mx my
    simp_rw [div_mul_div_comm, ← sq, div_div_eq_mul_div, mul_comm (n : ℝ)]
  have hclip {x : AssignedVector n} {m : ℝ} (hx : ∀ i, 0 ≤ x i)
      (hp : 0 < m) (hm : m ≤ 1 + h) (hc : clipMean - h ≤ clipAverage x) :
      clipMean - 2 * h ≤ clipAverage (fun i ↦ x i / m) := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
      clippedScore_div_ge (hx i) hp hm hh.1
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    unfold clipAverage at hc ⊢
    exact (le_div_iff₀ hnR).mpr (by nlinarith [(le_div_iff₀ hnR).mp hc])
  rw [hshape]
  refine ⟨?_, ?_, ?_, hclip (fun i ↦ (hx i).1) hxp hxU hcx,
    hclip (fun i ↦ (hy i).1) hyp hyU hcy, ?_⟩
  · change |mx * my - 1| ≤ 3 * h
    rw [abs_le]
    have h₁ := mul_le_mul hxL hyL (show 0 ≤ 1 - h by linarith [hh.2]) hxp.le
    have h₂ := mul_le_mul hxU hyU hyp.le (show 0 ≤ 1 + h by linarith [hh.1])
    have hsq : h ^ 2 ≤ h := by nlinarith [mul_nonneg hh.1 (show 0 ≤ 1 - h by linarith [hh.2])]
    constructor <;> nlinarith [sq_nonneg h]
  · intro i
    change z.1 i / mx ≤ 2 * L
    have hm := mul_nonneg hL (show 0 ≤ 2 * mx - 1 by linarith [hh.2])
    exact (div_le_iff₀ hxp).mpr (by nlinarith [hm, (hx i).2])
  · intro i
    change z.2 i / my ≤ 2 * L
    have hm := mul_nonneg hL (show 0 ≤ 2 * my - 1 by linarith [hh.2])
    exact (div_le_iff₀ hyp).mpr (by nlinarith [hm, (hy i).2])
  · change pairAverage a (fun i ↦ z.1 i / mx, fun i ↦ z.2 i / my) ≤ _
    have hmono : pairAverage a (fun i ↦ z.1 i / mx, fun i ↦ z.2 i / my) ≤
        pairAverage (a * (1 + h)) z := by
      apply div_le_div_of_nonneg_right _ hnR.le
      apply Finset.sum_le_sum
      intro i _
      change (if z.1 i / mx ≤ a ∧ z.2 i / my ≤ a then (1 : ℝ) else 0) ≤ _
      split_ifs with hp hq hq
      · rfl
      · exact (hq ⟨((div_le_iff₀ hxp).mp hp.1).trans (mul_le_mul_of_nonneg_left hxU ha.1),
          ((div_le_iff₀ hyp).mp hp.2).trans (mul_le_mul_of_nonneg_left hyU ha.1)⟩).elim
      · exact zero_le_one
      · rfl
    have hab : a ≤ a * (1 + h) := by nlinarith [mul_nonneg ha.1 hh.1]
    have hc := pairCDF_mono_step ha.1 hab
    have hh' : a * (1 + h) - a ≤ h := by nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) hh.1]
    linarith [hmono.trans hf]

end MarketFirstBridge.StableCountSeparation
