import PaperAlignment.RulesField
import PaperAlignment.SpeedRestriction
import PaperAlignment.FieldMean

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fieldBoundsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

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
variable {n : ℕ} {C α Z η : ℝ} {r : Rules}


open Trajectory (StripPoint fromPaper)
open Trajectory.Rules (PaperField)
open RealAxis (Controlled)

variable {θ : ℝ}

def GoodSpeeds (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C θ : ℝ) (r : Rules) : Prop :=
  ∀ n : ℕ, N < (n:ℝ)+1 → ∀ w L, Site W φ m B J R N L n w →
    ∀ v ∈ (r.tests N n).good w, FieldSpeed.Bounds N C w.2.1.2.1 (Gauge.leading w.2.1)
      (Tangent.Radii.radius N (max N (n:ℝ)) θ 0) v

theorem GoodSpeeds.paper (h : GoodSpeeds W φ m B J R N C θ r)
    (v : PaperField r N n η) (hn : N < (n:ℝ)+1)
    {p : StripPoint} (hp : PaperSite W φ m B J R N L η n p)
    (hd : fromPaper p ∈ r.domain N n) :
    let q := p.2.1.2.1
    let s₀ := Tangent.Radii.radius N (max N (n:ℝ)) θ 0
    |(v.velocity p).2.1 + Gauge.leading (fromPaper p).2.1*q^2| ≤
      (Tangent.cost C+1)*q^2*N^(-1/200:ℝ) ∧
    ‖kinetic (v.velocity p)‖ ≤ (184*(1+C)+1)*q*N^(-1/200:ℝ) ∧
    |(v.velocity p).1| * s₀^2 ≤ 2*N := by
  obtain ⟨x,hx,he,_⟩ := v.match_direction hd hp.2.1 hp.2.2
  obtain ⟨h₁,h₂,h₃⟩ := h _ hn _ _ hp.1 x hx
  have ha : (fromPaper p).2.1.2.1^2 = p.2.1.2.1 := Real.sq_sqrt hp.2.2.le
  rw [ha] at h₁ h₂
  dsimp only
  rw [he]
  refine ⟨?_,?_,?_⟩
  · have hh : (Trajectory.physicalSpeed (Real.sqrt p.2.1.2.1) x).2.1 +
        Gauge.leading (fromPaper p).2.1*p.2.1.2.1^2 =
        -(2*(fromPaper p).2.1.2.1*x.2.1-Gauge.leading (fromPaper p).2.1*p.2.1.2.1^2) := by
      simp only [Trajectory.physicalSpeed,fromPaper]
      ring
    rwa [hh,abs_neg]
  · change ‖-kinetic x‖ ≤ _
    rwa [norm_neg]
  change |-x.1| * _ ≤ _
  rwa [abs_neg]

end Critical.Shield.Method.Vary
