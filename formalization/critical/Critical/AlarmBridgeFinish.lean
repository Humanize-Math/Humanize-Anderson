import Critical.AlarmBridgeCoupling
import Critical.AlarmBridgeLift

/-! The finite mesh and spectral gap imply both Lipschitz estimates in
the shooting argument. The only remaining contribution to the sign of
the mass derivative comes from variation of the insertions. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgeFinishInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 220000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link
variable {A R T D₀ : ℝ} {p z : Record.Box} {v : Gauge W φ m B (scale j)}

private theorem price_large (φ : UnitTorusMollifier) (hB : 0 < B) (hR : 0 < R) :
    2*R ≤ massPrice φ B R := by
  let D := φ.exists_initialNoiseTest_scale.choose
  have ha : 2*R ≤ 2*(5*R)+4*D^2 := by linarith only [hR,sq_nonneg D]
  have hb : (1:ℝ) ≤ 8*(2+1+B+1) := by linarith only [hB]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  exact mul_le_mul ha ((Real.exp_le_one_iff.mpr (by norm_num : (-2:ℝ) ≤ 0)).trans hb)
    (Real.exp_pos _).le (by positivity)

theorem Region.budget {s : Gauge W φ m B N} (w : s.Region J R A D₀ T) :
    (2*Real.pi)^2 ≤ N ∧ 2*R*(2*Real.pi)^2 ≤ N := by
  refine ⟨?_,(mul_le_mul_of_nonneg_right
    (price_large φ (s.start 0).hb w.ridge.positive) (sq_nonneg _)).trans
      (w.wide.le.trans w.range.room)⟩
  have hh : 2*Real.pi ≤ 16 := by linarith only [Real.pi_le_four]
  exact (pow_le_pow_left₀ (by positivity) hh 2).trans
    ((by norm_num : (16:ℝ)^2 ≤ 256).trans w.range.large)

def Filtered (v : Gauge W φ m B (scale j)) (norms : Collar.normalized m)
    (J R T : ℝ) (p z : Record.Box) : Prop :=
  let f := curve j p z
  let l := low (scale j) T
  ∀ t ∈ Icc (0:ℝ) 1, ∀ᵐ c : ℝ, c ∈ Ioo l (high (scale j) T) →
    Interior (v.sample (f (t,c))) P R (v.terminalTest f t c) →
    |v.terminalTest f t c| < R →
    ∀ hx : Trajectory.Body.Safe β J (scale j) (f (t,l)), v.feedback norms (f (t,l)) hx c

theorem Region.motion (w : v.Region J R A D₀ T) (a : Ends β D₀ j p z)
    (norms : Collar.normalized m) (h : v.Filtered norms J R T p z) :
    ∃ κ C, v.Motion (curve j p z) (low (scale j) T) (high (scale j) T) R κ C := by
  have hs : ∀ x ∈ Rect (low (scale j) T) (high (scale j) T),
      Trajectory.Body.Safe β J (scale j) (curve j p z x) :=
    a.safe w.range w.small w.positive w.inside
  obtain ⟨C,hC,hc⟩ := v.terminal_curve a w.range w.small hs
  refine ⟨_,C,v.mass_motion norms w.order hs (fun _ _ => rfl) w.ridge.positive
    w.budget.1 w.budget.2 hC hc ?_⟩
  intro t ht
  filter_upwards [h t ht] with c hh hi hb h₀
  exact hh hi hb h₀ _

end Gauge
end Critical.Shield.Method.Vary

