import Critical.ClockTimeProjected

/-! The projected mean estimate with a small power loss, uniformly
in the choice of side at a switch. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance singleTimeCoarseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
variable {s : Gauge W φ m B L} {x : State} {e : TwoLoop.Endpoint}
open TwoLoop.Return
namespace Gauge

open Outer
open Trajectory (probeValue OperatorReading)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

variable {δ : ℝ} {rates : Contact.Rates} {tail : TailRange}


open TwoLoop.Physical



open Alarm.Mass.Force

theorem atTime_bound (h : PeelControl W φ q m 2 B J rates tail)
    (hb : 0 < B) (d : Family m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, AtTime W φ m B J N rates (C*tiny N^505) := by
  obtain ⟨C,hC,hc⟩ := WickPrefix.projected_first (scope:=fun _ => True) h hb d
  obtain ⟨X,hX⟩ := eventually_atTop.mp hc
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop X,eventually_gt_atTop (0:ℝ)] with N hX' hn
  intro v hl _ hv r _ j hj ha
  have hp := hX _ (hX'.trans hl) v rfl hv r j hj _ ha
  exact hp.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (tiny_pos v.p.i.length_pos).le (Real.rpow_le_rpow_of_nonpos hn hl (by norm_num)) _) hC)

theorem shift_bound (h : PeelControl W φ q m 2 B J rates tail)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (d : Family m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ {R : ℝ} {a : Trajectory.Rules},
      Gain W φ m B J R (rates.height φ β J) N a →
      Shift W φ m B J R N (C*tiny N^505) := by
  obtain ⟨C,hC,hc⟩ := atTime_shift (W:=W) (φ:=φ) (J:=J) hb hβ d rates
  obtain ⟨D,hD,hd⟩ := atTime_bound h hb d
  refine ⟨C*D,by positivity,?_⟩
  filter_upwards [hc,hd] with N h₁ h₂
  intro R a hg
  rw [mul_assoc]
  exact h₁ h₂ hg

theorem shift_of_order (hb : 0 < B) (hβ : β ≤ 1/100000000) (d : Family m)
    {D : ℝ} (hd : ∀ᶠ N in atTop, AtTime W φ m B J N rates (D/N)) :
    ∃ K : ℝ, ∀ᶠ N in atTop, ∀ {R : ℝ} {a : Trajectory.Rules}, K ≤ a.K →
      Gain W φ m B J R (rates.height φ β J) N a →
      Shift W φ m B J R N ((a.K/N)/2) := by
  obtain ⟨C,_,hc⟩ := atTime_shift (W:=W) (φ:=φ) (J:=J) hb hβ d rates
  refine ⟨2*(C*D),?_⟩
  filter_upwards [hc,hd,eventually_gt_atTop (0:ℝ)] with N h₁ h₂ hn
  intro R a hk hg M L g x hl hu ht hx hs j hj ha i l
  refine (h₁ h₂ hg g hl hu ht hx hs j hj ha i l).trans ?_
  rw [← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ)<2),div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [hk]) hn.le

end Gauge
end Critical.Shield.Method.Vary
