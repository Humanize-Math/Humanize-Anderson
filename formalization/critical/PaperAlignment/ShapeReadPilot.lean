import Critical.OriginBeamPilot
import PaperAlignment.ShapeReadPrices
import PaperAlignment.ShapeReadSquare

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance segBeamPilotInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance altovBeamPilotTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
open Outer Shot
theorem segment_pilot (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1),
    ∀ {A θ : ℝ} {s : Gauge W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ),
    w ∈ Plate β J A → 0 < w.2.1.2.1 → w.2.1.2.1^2*N ≤ 64 →
    hw.self_of_nhds.Activation (s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0)))
      (Real.exp (-β*A)) →
    let r := s.scheduled p hu (Nat.zero_le _)
    let h := hw.self_of_nhds
    Pilot (Seed.product P) (r.centeredMode h)
      (primary (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) (Seed.copy W 0) h.data.i w.2.1.2.1) w.2.1.2.1 := by
  filter_upwards [segment_read_cost W φ ψ m hprof B J hu,
    segment_prices φ ψ,grows.eventually (eventually_ge_atTop (16:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1)),grows.eventually (eventually_ge_atTop (2*J))]
      with N he hpr h₁ h₂ h₃
  intro tₛ htₛ A θ s w hw p hp hg hq ha r h
  let ℓ := stretch N A θ (-w.1)
  obtain ⟨hl,hh⟩ := Plate.limits hp (zero_le_one.trans (p.positive.le.trans p.low))
  have hs : Tangent.Origin.Small (root N) w.2.1.2.1 ℓ :=
    Tangent.Origin.small p hl hh h₁ h₂ hg hq
  have hp' := hpr (p.low.trans hl) htₛ
  have hQ : matrixCube (G w.2.1) (1/8) := by
    rw [← (values h.pos w.2.1 h.inside).2.2]
    exact h.cube
  have hi : h.data.i.ε = Real.exp (-(-w.1)) := record_scale h.pos w.2.1
  have hi' := r.mode_integrable h
  have hb' : |(Real.exp (-(-w.1))*ℓ)^2*(w.2.1.1-1)| ≤
      root N ^ 5 * w.2.1.2.1 ^ 2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    let ε := Real.exp (-(-w.1))
    have hε : 0 < ε := Real.exp_pos _
    have hm : |w.2.1.1-1| ≤ root N*w.2.1.2.1^2/ε^2 :=
      hp.2.2.bound.le.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)) (sq_nonneg _))
    refine (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans ?_
    change (ε*ℓ)^2 * _ ≤ _
    rw [show (ε*ℓ)^2 * (root N*w.2.1.2.1^2/ε^2) = ℓ^2*(root N*w.2.1.2.1^2) by field_simp; ring]
    have hℓ := zero_le_one.trans hs.lower
    have hr := zero_le_one.trans hs.unit
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hℓ hs.upper 2)
      (by positivity)).trans_eq (by ring)
  obtain ⟨h₁,h₂⟩ := primary_read (Seed.copy W 0) h.data.i hQ hi hp' hs hb'
    hi' (he htₛ s hw p hp ha hQ 0 0)
  obtain ⟨h₃,h₄⟩ := primary_square (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) (Seed.copy W 0) h.data.i w.2.1.2.1
  exact ⟨hg,hi',r.mode_centered h,h₂,(primary_int _ _ _ _).1,h₃,h₄,h₁⟩

end Gauge
end Critical.Shield.Method.Vary
