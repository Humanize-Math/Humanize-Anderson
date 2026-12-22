import Critical.OriginBeamRow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovBeamPilotInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovBeamPilotTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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



open Outer

variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc

theorem pilot_mode_finite :
    Integrable (Tangent.Match.constantMode (c₀)) ν₀ := by
  obtain ⟨hi,-⟩ := Outer.diagonal_int 0 (c₀)
    (div_nonneg q.setup.bound s.startTime_pos.le)
    (fun z => h.bounded p.bound (restore W z)) (Seed.product P)
  exact hi.re

theorem mode_integrable : Integrable (p.centeredMode h) ν₀ :=
  (p.pilot_mode_finite h).sub (integrable_const _)

theorem mode_centered : (∫ z, p.centeredMode h z ∂ν₀) = 0 := by
  unfold centeredMode
  rw [integral_sub (p.pilot_mode_finite h) (integrable_const _)]
  simp

end Shot
open Outer Shot

theorem ReadCost.pilot {hu : β ≤ 1/100000000} (he : ReadCost W φ m B J N hu)
    (hp : w ∈ Plate β J A) (hv : BaseWindow φ β J N)
    (ht : Tangent.Origin.Window φ J C N)
    (p : Fit N A θ) (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64)
    (ha : hw.self_of_nhds.Activation (s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0)))
      (Real.exp (-β*A))) :
    let r := s.scheduled p hu (Nat.zero_le _)
    let h := hw.self_of_nhds
    Pilot (Seed.product P) (r.centeredMode h)
      (primary φ (Seed.copy W 0) h.data.i w.2.1.2.1) w.2.1.2.1 := by
  intro r h
  obtain ⟨hs,hb⟩ := Plate.origin hp ht hu p hg hq
  obtain ⟨hp',-, -,hQ,-⟩ := hv hp hu p hs
  have hi : h.data.i.ε = Real.exp (-(-w.1)) := record_scale h.pos w.2.1
  have hi' := r.mode_integrable h
  have hb' : |(Real.exp (-(-w.1))*stretch N A θ (-w.1))^2*(w.2.1.1-1)| ≤
      root N ^ 5 * w.2.1.2.1 ^ 2 := hb.mass
  obtain ⟨h₁,h₂⟩ := primary_read (Seed.copy W 0) h.data.i hQ hi hp' hs hb'
    hi' (he s hw p hp ha hQ 0 0)
  obtain ⟨h₃,h₄⟩ := primary_square φ (Seed.copy W 0) h.data.i w.2.1.2.1
  exact ⟨hg,hi',r.mode_centered h,h₂,(primary_int _ _ _ _).1,h₃,h₄,h₁⟩

end Gauge
end Critical.Shield.Method.Vary

