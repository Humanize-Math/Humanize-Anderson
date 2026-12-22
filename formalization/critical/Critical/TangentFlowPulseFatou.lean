import Critical.TangentFlowPulseMove
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Transfer of point moments to the closed right face of a grid plate. -/
noncomputable section
namespace Critical.Tangent.Even
open MeasureTheory Filter Topology
open scoped ENNReal

theorem Bound.lim {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {F : ℕ → Z → ℂ} {f : Z → ℂ} {p : ℕ} {a : ℕ → ℝ} {A : ℝ}
    (hb : ∀ i, Bound μ p (F i) (a i)) (hf : Measurable f)
    (ht : Tendsto a atTop (𝓝 A))
    (h : ∀ᵐ z ∂μ, Tendsto (fun i => F i z) atTop (𝓝 (f z))) : Bound μ p f A := by
  refine ⟨ge_of_tendsto ht (.of_forall fun i => (hb i).pos),hf.aestronglyMeasurable,?_⟩
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (p:=(p:ℝ≥0∞)) (fun i => (hb i).measured) f h).trans ?_
  have hlim := (ENNReal.continuous_ofReal.tendsto A).comp ht
  exact (liminf_le_liminf (.of_forall fun i => (hb i).upper)).trans_eq hlim.liminf_eq

end Critical.Tangent.Even
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentPulseFatouInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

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

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source
open Tangent.Even
variable {rates : Contact.Rates} {e : TailRange}




theorem boundary_slot {Y : ℝ} (a : s.Account Y) (hj : j ≤ s.grid.k)
    (hy : y ∈ s.grid.arc j) (p : UnitTorus × UnitTorus) {δ : ℝ} (ht : 0 < δ)
    (L : Input → ℝ) (hc : ContinuousAt L w) {l : ℕ}
    (hf : ∃ᶠ u in 𝓝 w, ∃ g : s.Room u,
      Bound ν₀ l (fun z => physicalHeatSmoothedKernel ht ((g.contact hj hy).field z) p) (L u)) :
    Bound ν₀ l (fun z => physicalHeatSmoothedKernel ht ((h.contact hj hy).field z) p) (L w) := by
  obtain ⟨b,hb,hg⟩ := exists_seq_forall_of_frequently hf
  choose g he using hg
  exact Bound.lim he (Arc.meas_kernel (h.contact hj hy).field_meas ht p.1 p.2)
    (hc.tendsto.comp hb) (h.moving_slot a g hj hy hb ht p)

end Room
end Gauge
end Critical.Shield.Method.Vary
