import Critical.ResetSchedule
import Critical.ResetFixed

/-! The facts used at an integer change. The cap for the incoming
schedule is tested before, rather than after, applying an insertion. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact

structure IncomingFacts (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) : Prop where
  compare : ∀ {A M : ℝ}, N ≤ A → M = (⌊A⌋₊:ℝ)+1 →
    ∀ (g : Gauge W φ m B A) (v : Gauge W φ m B M) (z : Trajectory.Body),
    Trajectory.Body.Safe β J M z →
    ∀ {i j : ℕ} {t : ℝ}, t ≤ -β*M →
    Face (g.rolling M z) t i → Face (v.sample z) t j →
    Through (v.sample z) P t R →
    (PrefixCap (g.rolling M z) P i t R ∨ (i = 0 ∧ t = g.grid.logPoint 0)) →
    |heightAt (g.rolling M z) P i t - heightAt (v.sample z) P j t| ≤ (v.sample z).i.variance
  jump : ∀ {A M : ℝ}, N ≤ A → M = (⌊A⌋₊:ℝ)+1 →
    ∀ (g : Gauge W φ m B A) (z : Trajectory.Body), Trajectory.Body.Safe β J M z →
    ∀ i < g.grid.k, let t := g.grid.logPoint (i+1)
    t ≤ -β*M → PrefixCap (g.rolling M z) P i t R →
    |heightAt (g.rolling M z) P i t - heightAt (g.rolling M z) P (i+1) t| ≤
      (g.rolling M z).i.variance
  fixed : ∀ {A M : ℝ}, N ≤ A → M = (⌊A⌋₊:ℝ)+1 →
    ∀ (g : Gauge W φ m B A) (v : Gauge W φ m B M) (z : Trajectory.Body),
    Trajectory.Body.Safe β J M z →
    ∀ {i j : ℕ} {t : ℝ}, t ≤ -β*M →
    Face (g.rolling M z) t i → Face (v.sample z) t j →
    Through (v.sample z) P t R → PrefixCap (g.rolling M z) P i t R →
    ∀ {y w : Contact (Space Ω) β}, Solution (g.rolling M z) i t y →
    Solution (v.sample z) j t w →
    |y.physicalMean (supply P) - w.physicalMean (supply P)| ≤ Real.exp (-(β*M)/60)

end Critical.Shield.Reset
