import Critical.TransitArcGreenPhysical
import Critical.TangentFlowPulseMove
import Critical.SpatialTotalSupport
import Critical.OriginFieldRamp

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance trialGreenClosedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 295000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room


variable (h : s.Room w)
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}

variable [StandardBorelSpace Ω] [Nonempty Ω]


open Shot.Thermal Board.Green

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem column_open {c : Contact (ℕ → Ω) β}
    {d : ℕ → Contact (ℕ → Ω) β} {z : ℕ → Ω} {r τ D : ℝ}
    (hs : ∀ i, (d i).s = c.s) (ha : ∀ i, (d i).a = c.a)
    (hg : Tendsto (fun i => (d i).G z) atTop (𝓝 (c.G z)))
    (hn : ¬ColumnTest c z τ r D) :
    ∀ᶠ i in atTop, ¬ColumnTest (d i) z τ r D := by
  by_contra h
  have hh : ∃ᶠ i in atTop, ColumnTest (d i) z τ r D := h
  obtain ⟨a,ht,hq⟩ := exists_seq_forall_of_frequently hh
  apply hn
  intro F hF hτ y R Q ρ hQ hR x
  have he (i : ℕ) : (d i).S = c.S := congrArg RealAxis.HeatSymbol.time (hs i)
  have he' (i : ℕ) : markedSource (d i) x = markedSource c x := by
    unfold markedSource
    simp only [ha i,hs i,he i]
  let f := markedSource c x
  have hc : Continuous (fun T : UnitTorusOperator => T f) := by fun_prop
  have hf : Tendsto (fun n => (d (a n)).G z f) atTop (𝓝 (c.G z f)) :=
    (hc.tendsto _).comp (hg.comp ht)
  constructor
  · have h₀ : Tendsto (fun i => f - c.a.L c.s ((d (a i)).G z f)) atTop
        (𝓝 (f - c.a.L c.s (c.G z f))) :=
      tendsto_const_nhds.sub (((c.a.L c.s).continuous.tendsto _).comp hf)
    rw [eq_sub_of_add_eq (response_equation c z x)]
    refine le_of_tendsto h₀.norm (Eventually.of_forall fun i => ?_)
    have hh := (hq i hF hτ hQ hR x).1
    rw [eq_sub_of_add_eq (response_equation (d (a i)) z x),he (a i),he' (a i),ha (a i),hs (a i)] at hh
    exact hh
  · have h₀ := (Q.continuous.tendsto _).comp hf
    refine le_of_tendsto h₀.norm (Eventually.of_forall fun i => ?_)
    have hh := (hq i hF hτ hQ hR x).2
    rw [he (a i),he' (a i)] at hh
    exact hh

theorem trial_measurize {Ξ : Type} [MeasurableSpace Ξ]
    (μ : Measure Ξ) (P : Ξ → Prop) {U : ℝ} (hh : μ.real {z | ¬P z} ≤ U) :
    ∃ E, MeasurableSet E ∧ μ.real E ≤ U ∧ ∀ z ∉ E, P z := by
  let V := {z | ¬P z}
  refine ⟨toMeasurable μ V,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [Measure.real_def,measure_toMeasurable]
    exact hh
  intro z hz
  exact Classical.byContradiction fun hn => hz (subset_toMeasurable μ V hn)

end Room
end Gauge
end Critical.Shield.Method.Vary
