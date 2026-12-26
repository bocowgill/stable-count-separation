/-
Copyright 2026 The Market First Bridge Contributors.
The switching-cost model includes material Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Exponential

/-!
# Quantitative stable-count separation

The local definitions give both statements their full meaning with Mathlib imports alone.
They agree with the market model and the statements used in the proof development.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SwitchingCostMatching

/-- The two utilities for each firm-worker pair. `false` indexes the firm and `true` the worker. -/
abbrev Profile (n : ℕ) (w : ℕ := n + 1) := (Bool × Fin n × Fin w) → ℝ

/-- A matching assigns every firm a distinct worker. -/
abbrev Matching (n : ℕ) (w : ℕ := n + 1) := Fin n ↪ Fin w

/-- A pair blocks if the firm gains more than the switching cost and the worker either has no
partner or gains more than the switching cost. -/
def IsBlockingPair {n w : ℕ} (p : Profile n w) (ε : ℝ) (m : Matching n w) (i : Fin n)
    (j : Fin w) : Prop :=
  j ≠ m i ∧ p (false, i, m i) + ε < p (false, i, j) ∧
    ∀ k, m k = j → p (true, k, j) + ε < p (true, i, j)

/-- A matching is stable at cost $\varepsilon$ if no pair blocks at that cost. -/
def IsStable {n w : ℕ} (p : Profile n w) (ε : ℝ) (m : Matching n w) : Prop :=
  ∀ i j, ¬ IsBlockingPair p ε m i j

/-- The law of independent rate-one exponential utilities. -/
noncomputable def profileMeasureWithWorkers (n w : ℕ) : Measure (Profile n w) :=
  Measure.pi fun _ ↦ expMeasure 1

end SwitchingCostMatching

namespace MarketFirstBridge

open SwitchingCostMatching

/-- A perfect matching in a balanced market. -/
abbrev PerfectMatching (n : ℕ) := Equiv.Perm (Fin n)

open scoped Classical in
/-- All perfect matchings stable in the realized market at the given switching cost. -/
noncomputable def stableMatchings {n : ℕ} (p : Profile n n) (ε : ℝ) :
    Finset (PerfectMatching n) :=
  Finset.univ.filter fun M ↦ IsStable p ε M.toEmbedding

/-- The number of stable matchings in the realized market. -/
noncomputable def stableCount {n : ℕ} (p : Profile n n) (ε : ℝ) : ℕ :=
  (stableMatchings p ε).card

/-- The fixed cost sequence $\varepsilon_n = \log n/(6\sqrt n)$. -/
noncomputable def switchingCost (n : ℕ) : ℝ :=
  Real.log n / (6 * Real.sqrt n)

/-- The expected number of stable matchings under the ordinary market law. -/
noncomputable def expectedStableCount (n : ℕ) (ε : ℝ) : ℝ :=
  ∫ p, (stableCount p ε : ℝ) ∂profileMeasureWithWorkers n n

namespace StableCountSeparation

/-- The count of stable matchings relative to its ordinary-market expectation. -/
noncomputable def relativeCount {n : ℕ} (ε : ℝ) (p : Profile n n) : ℝ≥0∞ :=
  ENNReal.ofReal ((stableCount p ε : ℝ) / expectedStableCount n ε)

/-- The market law weighted by its number of stable matchings. -/
noncomputable def countWeightedMarket (n : ℕ) (ε : ℝ) : Measure (Profile n n) :=
  (profileMeasureWithWorkers n n).withDensity (relativeCount ε)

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

end StableCountSeparation

end MarketFirstBridge

namespace StableCountRegistry

open MarketFirstBridge.StableCountSeparation

/-- A measurable detector separates the two market laws at the squared log rate. -/
theorem quantitativeStableCountSeparation : QuantitativeSeparation := by
  sorry

/-- The normalized stable count satisfies the corresponding ordinary-market upper tail. -/
theorem quantitativeStableCountTail : QuantitativeCountTail := by
  sorry

end StableCountRegistry
