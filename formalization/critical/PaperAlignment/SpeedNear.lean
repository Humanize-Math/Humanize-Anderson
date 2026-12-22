import PaperAlignment.SpeedRestriction

/-! Convex restrictions retaining the three speeds in physical variables. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance speedNearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Trajectory (DirectionTest)

namespace FieldSpeed
variable {θ g d : ℝ} {v y : State} {D₀ : DirectionTest}


theorem leading_cont (hl : 0 < Gauge.leading w.2.1) :
    ContinuousAt (fun p : Input => Gauge.leading p.2.1) w := by
  have hc : Continuous (fun x : State => G x) :=
    continuous_pi fun i => continuous_pi fun j => continuous_G i j
  have hp := inv_pos.mp hl
  exact ((continuous_const.mul (hc.matrix_det.sqrt.comp
    (continuous_fst.comp continuous_snd))).continuousAt).inv₀ hp.ne'

theorem near (ha : A = max N (n:ℝ)) (hg : 0 < w.2.1.2.1)
    (hn : 0 < N) (hl : 0 < Gauge.leading w.2.1)
    (hq : |2*w.2.1.2.1*v.2.1 - Gauge.leading w.2.1*(w.2.1.2.1^2)^2| ≤
      Tangent.cost C*(w.2.1.2.1^2)^2*N^(-1/200:ℝ))
    (hk : ‖kinetic v‖ ≤ 184*(1+C)*w.2.1.2.1^2*N^(-1/200:ℝ))
    (hm : |v.1| * Tangent.Radii.radius N A θ 0 ^ 2 ≤ 2*N)
    (h : D₀.Near N n w v) : (guard W φ m B J R C θ D₀).Near N n w v := by
  let c (p : Input) := p.2.1.2.1
  have hc : ContinuousAt c w := by unfold c; fun_prop
  have hz : 0 < c w := hg
  have h₁ : ∀ᶠ p in 𝓝 w,
      |2*c p*v.2.1 - Gauge.leading p.2.1*(c p^2)^2| <
        (Tangent.cost C+1)*(c p^2)^2*N^(-1/200:ℝ) := by
    refine ContinuousAt.eventually_lt ?_ ?_ ?_
    · exact ((((continuousAt_const.mul hc).mul continuousAt_const).sub
        ((leading_cont hl).mul ((hc.pow 2).pow 2))).abs)
    · fun_prop
    exact hq.trans_lt (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
      (lt_add_one _) (by positivity)) (by positivity))
  have h₂ : ∀ᶠ p in 𝓝 w, ‖kinetic v‖ < (184*(1+C)+1)*c p^2*N^(-1/200:ℝ) := by
    refine ContinuousAt.eventually_lt continuousAt_const (by fun_prop) ?_
    exact hk.trans_lt (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
      (lt_add_one _) (by positivity)) (by positivity))
  rw [ha] at hm
  filter_upwards [h,h₁.filter_mono nhdsWithin_le_nhds,h₂.filter_mono nhdsWithin_le_nhds]
    with p hp hi hj
  exact ⟨hp,fun _ _ _ => ⟨hi.le,hj.le,hm⟩⟩

end FieldSpeed
end Critical.Shield.Method.Vary
