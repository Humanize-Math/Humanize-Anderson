import Critical.ClockProfileLaw

/-! Endpoint normalization before the loop estimates determine the finite part. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance profileEndpointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Projected
variable (p : s.Projected x K N δ)


theorem coeff_pos : 0 < p.coeff := by
  have := p.data.jacobian
  unfold coeff
  positivity

theorem charge_pos (h : p.Ready) : 0 < p.firstCharge := by
  have hp := (h.bounds _ (p.data.prior 0) _ (p.chosen 0)).1
  simpa only [zero_mul] using (lt_div_iff₀ p.data.jacobian).mp hp

theorem safe_sq (hx : Trajectory.Body.Safe β J L x) : 0 < x.2.1^2 := by
  have hp := Real.pi_pos.trans_le hx.strength.1
  exact sq_pos_of_pos (pos_of_mul_pos_left hp (Real.sqrt_nonneg _))

/-- The later estimates use the measured initial value and the physical
clock directly, so the as yet unassigned finite part is kept in the remainder. -/
def endpoint (h : p.Ready) (hx : Trajectory.Body.Safe β J L x)
    (hb : -L < p.beginTime) (hf : p.finish < 0) : TwoLoop.Endpoint where
  run := p.run h
  D := p.coeff
  q := x.2.1^2
  A := 0
  L := L
  U := (p.firstCharge-x.2.1^2)/(x.2.1^2)^2
  b₀ := p.firstCharge
  e := (p.firstCharge-x.2.1^2)/(x.2.1^2)^2 - p.coeff*(p.beginTime+L) + p.coeff/2
  r := min ((p.run h).value 0) (1/(p.coeff*x.2.1^2))
  microscopic := hb
  macroscopic := hf
  hq := safe_sq hx
  hD := p.coeff_pos
  hU := by change _ = p.coeff*(p.beginTime+L) + _ - _ + _; ring
  hsmall := by
    have hq := safe_sq hx
    rw [show 1+x.2.1^2*((p.firstCharge-x.2.1^2)/(x.2.1^2)^2)=p.firstCharge/(x.2.1^2) by
      field_simp; ring]
    exact div_pos (p.charge_pos h) hq
  hlow := by have := safe_sq hx; field_simp
  hr := lt_min (zero_lt_one.trans_le ((p.run h).large 0 (Nat.zero_le _)))
    (div_pos zero_lt_one (mul_pos p.coeff_pos (safe_sq hx)))
  hra := min_le_left _ _
  hry := min_le_right _ _

theorem atPoint (h : p.Ready) (hx : Trajectory.Body.Safe β J L x)
    (hb : -L < p.beginTime) (hf : p.finish < 0) :
    AtPoint (p.endpoint h hx hb hf) L x := by
  refine ⟨rfl,?_,rfl⟩
  change 1/(p.coeff*x.2.1^2) = 2*Real.pi^2/x.2.1^2 * Real.sqrt (Trajectory.Body.G x).det
  unfold coeff
  rw [one_div,mul_inv_rev,inv_inv,div_eq_mul_inv]
  ring

end Projected
end Gauge
end Critical.Shield.Method.Vary
