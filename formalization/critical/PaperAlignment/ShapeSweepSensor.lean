import PaperAlignment.ShapeSweepRead
import PaperAlignment.ShapeSweepJetFinal

/-! Uniform price for the smoothed tests at a reachable state. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep
open Trajectory
local instance sweepSensorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {L : ℝ} {hL : 0 < L}

variable {base : Frame} {x z : Place} {C e b s : ℝ} {K : Set Place}

open RealAxis Shield Shield.Method Shield.Method.Vary
variable {β N B D : ℝ} {q : Seed.Plan β} {m : Method q.setup}
  {F : ShapeGauges W φ ψ m D L}
local notation "Input" => ℝ × Body × Body
local notation "Coord" => Set.Icc (0:ℝ) 1
open Tangent Tangent.Radii Gauge.Shot ShapeGauges
open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "Op" => UnitTorusOperator
variable {τ α H : ℝ} {w : Place}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
variable [StandardBorelSpace Ω] [Nonempty Ω]

def tangent (F : ShapeGauges W φ ψ m D L) (C H : ℝ)
    (w : Place) (h : w.1 ∈ Icc (0:ℝ) 1) (hu : β ≤ 1/100000000) : Prop :=
  ∃ (hw : ∀ᶠ u in 𝓝 (input L w), (F.pinned ⟨w.1,h⟩).Room u),
  (ν₀).real (hw.self_of_nhds.safe (F.grid.firstFace (-Critical.Budget.a*L)))ᶜ ≤ Real.exp (-(Gauge.crudePrice m+2)*L) ∧
  ∃ (N τ : ℝ) (d : Fit N L τ) (U : ℕ → Bloc → (ℕ → Ω) → Op) (v : Body),
  (shapeSensor hw d hu U).Controlled C H L w.2.2.1 v ∧
  ∃ (Γ I : Type) (_ : MeasurableSpace Γ)
    (D' : hw.self_of_nhds.RawMotion (F.grid.firstFace (-Critical.Budget.a*L)) Γ I),
    U (count N L τ) (Match.ShapeSolve.vector (radius N L τ 0) w.2.2.1 v) = D'.response (F.grid.firstFace (-Critical.Budget.a*L))

theorem tangent.tests {h : w.1 ∈ Icc (0:ℝ) 1} {hu : β ≤ 1/100000000}
    (ht : tangent F C H w h hu)
    (r : TapeReady F) (hA : 64 ≤ L) (hP : Match.ShapeSolve.price C H ≤ L)
    (hC : 1 ≤ C) (hα : 10*α ≤ Critical.Budget.tau Critical.Budget.a)
    (he : C*Real.exp (-5*α*L) ≤ e) :
    ∃ v, mobile L (Match.ShapeSolve.price C H) w v ∧ Sweep.tests F w v e := by
  obtain ⟨hw,hbad,N,τ,d,U,v,hc,Γ,I,inst,Y,hU⟩ := ht
  letI : MeasurableSpace Γ := inst
  refine ⟨v,⟨hc.2.2.1,hc.2.1⟩,?_⟩
  intro rₐ rᵦ a θ ha hb ht hr hθ hr₀ ha₀ f hf
  exact r.final_test hw d hu hA hP hbad hC hα he hc Y hU ha hb ht hr hθ hr₀ ha₀ hf

end Sweep
end Critical.Shape
