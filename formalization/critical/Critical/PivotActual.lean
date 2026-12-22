import Critical.PivotCoefficient
import Critical.PivotMicroscopic
import Critical.PivotRecursion

/-! Block estimates tested on the measured rows. There is no
choice of a boundary map or of the two initial scalar shifts. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotActualInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Shooting
variable (h : Regime C N θ) (p : Fit N A θ) (hu : β ≤ 1/100000000)
    (w : Input) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (s : Gauge W φ m B A) (hw : ∀ᶠ u in 𝓝 w, s.Room u)

def Measured (n : ℕ) (r : Rules) (R : ℝ) : Prop :=
  ∃ e : Gauge.Bounds,
    let g := w.2.1.2.1
    let d := Gauge.leading w.2.1
    let T := s.measurements p hu hw e
    let α := Tangent.Radii.amplitude N A θ (-w.1) g
    let z := h.geometry p hg hq
    Leading (T.m 0) (T.b 0) C d N g α ∧
    ∀ a b, Matched (T.m 0) (T.b 0) C d N g a b → |a| ≤ 2*C*α^2 →
      T.Initial (z.budget h.ready) z.size a b ∧ T.Iteration (z.budget h.ready) z.size a b ∧
      ∀ ρ : State, let x := Tangent.Match.trial a b g (1,ρ)
        let P := s.scheduled p hu (le_refl (Tangent.Radii.count N A θ))
        let F := P.spectrum hw.self_of_nhds hw (Tangent.Radii.radius N A θ 0) x
        F 0 = 0 →
        P.varianceRow hw.self_of_nhds hw (Tangent.Radii.radius N A θ 0) x = 0 →
        Tangent.Match.project F = 0 →
          EndTest s w n r N θ C d g R x (e.D (Tangent.Radii.count N A θ) x)

theorem measured (hc : 1 ≤ C) (hp : w ∈ Gauge.Plate β J A)
    (hm : Measured h p hu w hg hq s hw n r R) :
    AtPoint h p hg hq s w n r R := by
  obtain ⟨e,hl,hb⟩ := hm
  obtain ⟨h₁,h₂⟩ := Gauge.Plate.limits hp s.pos.le
  have hd := (Gauge.leading_le hp.2.2 (by linarith only [hu]) (s.pos.trans_le h₁)).2.trans hc
  refine ⟨s.measurements p hu hw e,Gauge.leading w.2.1,
    hl.estimates hd (h.short_bound p h₁ h₂ hq),?_⟩
  intro a b hf
  obtain ⟨hi,ht,he⟩ := hb a b hf (hl.localized hf.slope hf.mass)
  refine ⟨hi,ht,?_⟩
  intro ρ x hv
  obtain ⟨h₃,h₄,h₅⟩ := (s.vanish p hu hw e x).mp hv
  exact he ρ h₃ h₄ h₅

end Shooting
end Critical.Shield.Method.Vary
