import Critical.PivotContinued
import Critical.TransitFreezeRules

/-! Local selection for the fixed terminal reference. The two
ordinary mean observations share a single solution of the boundary system. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotStillFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}



variable {δ c α : ℝ}

theorem continued_still (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R C α : ℝ)
    (hB : 0 < B) (hu : β ≤ 1/100000000)
    (hclip : OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hclip' : OffBall.Clipping W φ (Gauge.crudePrice m.half + 2) (B/2))
    (hα : 10*α ≤ Critical.Budget.tau Critical.Budget.a)
    (hC : 24 ≤ C) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m.half B M)) (hj : 0 < J)
    (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c)
    (hK : 184*(1+C)*64 ≤ K) (hc' : c ≤ 1/100)
    (hv : ∀ᶠ N in atTop, Tangent.Origin.Window φ J C N)
    (hs : ∀ᶠ N in atTop, Gauge.StrongSafe W φ m B J R N) (hm : m.Profiles) :
    ∀ᶠ N in atTop, Gauge.Covered W φ m B J R N → Gauge.Core W φ m B J R N →
      Gauge.Covered W φ m.half B J R N → SharedSites W φ m B J R N →
      ContinuedTests W φ m B J R N C θ hu →
      SlopeSampledTests W φ m B J R N C θ
        (Gauge.stillInstrument W φ m B J R hk hd hc C α) hu := by
  let r := observeStill W φ m B J R C α (Gauge.physicalRule W φ m B J R hk hd hc)
  have he := Pivot.control W φ m J R C hB hu hclip hclip' (by linarith only [hC])
    hg hj r hK hc'
  filter_upwards [Gauge.slope_ready W φ m J hu hC hv hs hm,he,
    Gauge.still_control W φ m J R C α hu hclip (by linarith only [hC]) hα,
    eventually_ge_atTop C,hs,Gauge.vary_inputs W φ m hm B J hu
      (by linarith only [hC] : 0 ≤ C)] with N h₁ h₂ h₄ h₃ hs₀ hv₀
  intro hcov hcore hcov' hshared ht
  refine ht.slope (by linarith only [hC]) h₃ hcov h₁ hs₀ (@hv₀) (h₄ hcov)
    (h₂ hcov hcore hcov' ?_) ?_
  · intro n u a ha hy
    exact still_good.mpr ⟨Gauge.sensor_good.mpr ha,hy⟩
  intro n _ w _ hw
  exact Gauge.still_outside hk hd hc C α (by linarith only [hC,h₃]) hshared hw

end Critical.Shield.Method.Vary
