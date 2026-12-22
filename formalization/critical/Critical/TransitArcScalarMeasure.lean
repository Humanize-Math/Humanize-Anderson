import Critical.TransitArcScalarColumns
import Critical.TransitArcScalarReal
import Critical.TangentThirdRead
import Critical.TransitArcMeanRow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarMeasureInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance arcScalarMeasureTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f : H}



open scoped ComplexConjugate
open Room
namespace Shot



variable {X Y U : Ω → ℝ}
local notation "μ" => (P : Measure Ω)

open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "Bloc" => Tangent.Match.Velocity MatrixData

private theorem centered_sq (f : Ω → ℝ) (hi : Integrable f μ)
    (hf : Integrable (fun z => f z*f z) μ) :
    Alarm.Mass.cov μ f f = ∫ z, (f z - ∫ u, f u ∂μ)^2 ∂μ := by
  let a := ∫ u, f u ∂μ
  have he : (fun z => (f z-a)^2) = fun z => f z*f z-(f z*(2*a)-a^2) := by
    funext z
    ring
  change _ = ∫ z, (f z-a)^2 ∂μ
  rw [he,integral_sub hf (by exact (hi.mul_const _).sub (integrable_const _)),
    integral_sub (hi.mul_const _) (integrable_const _),integral_mul_const,
    integral_const,measureReal_univ_eq_one,one_smul]
  unfold Alarm.Mass.cov a
  ring

theorem scalar_start (hw : ∀ᶠ u in 𝓝 w, s.Room u) (σ ρ : ℝ) (X : Bloc) :
    let V := h.records σ X (s.grid.firstFace y) y
    Cubic.Feed.Scalar.base ν₀ V = (∫ z, (p.centeredMode h z)^2 ∂ν₀) ∧
    Cubic.Feed.Scalar.mark ν₀ V ρ = p.varianceRow h hw σ X / ρ := by
  intro V
  have he : V = (p.channels h σ).channels X := p.records_eq h σ X
  constructor
  · let f := Match.constantMode (c₀)
    let Y := (p.channels h σ).sample 0 0
    have hy : ∀ z, Y z = (f z : ℂ) := p.sample_zero h σ
    have hi : Integrable f ν₀ := p.pilot_mode_finite h
    have hi' : Integrable Y ν₀ := by
      rw [show Y = _ from funext hy]
      exact hi.ofReal
    have hh : Integrable (Y*Y) ν₀ := ((p.channels_good h σ hw).values 0 0).right hi'
    have hm : Integrable (fun z => f z*f z) ν₀ := by
      have hh' : (fun z => f z*f z) = fun z => ((Y*Y) z).re := by
        funext z
        rw [Pi.mul_apply,hy,← Complex.ofReal_mul,Complex.ofReal_re]
      rw [hh']
      exact hh.re
    rw [he,Cubic.Feed.Scalar.base_real (f:=f) hy]
    exact centered_sq f hi hm
  rw [he]
  exact congrArg (fun z : ℝ => z/ρ) (p.marginal_variance h hw σ X)

end Shot
end Gauge
end Critical.Shield.Method.Vary
