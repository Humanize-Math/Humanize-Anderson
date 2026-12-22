import Critical.ClockProfileEndpoint

/-! The clock run and both of its readings come from the physical subarcs. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance profileInitialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem in_window (hN : 2 ≤ N) (hw : Window N (Real.exp (p.beginTime+L))) :
    -L < p.beginTime := by
  have he := (Real.one_lt_rpow (show 1 < N by linarith only [hN])
    (show (0:ℝ) < 1/100 by norm_num)).trans_le hw.lower
  by_contra! h
  have hh := Real.exp_le_one_iff.mpr (show p.beginTime+L ≤ 0 by linarith only [h])
  exact not_le.mpr he (by simpa only [one_pow] using pow_le_pow_left₀ (Real.exp_pos _).le hh 2)

theorem initial (h : p.Ready) (hx : Trajectory.Body.Safe β J L x) (hN : 2 ≤ N)
    (hy : p.Stopped y) (hy' : y < 0) (h₀ : p.Initial hx) :
    ∃ e : TwoLoop.Endpoint, AtPoint e L x ∧ s.InitialAt hx e K N δ y ∧
      e.run.time e.run.n = p.finish ∧ e.run.value e.run.n = p.finalValue := by
  obtain ⟨hw,h₁,hmean,hsq,hkin⟩ := h₀
  have hb := p.in_window hN hw
  have hf : p.finish < 0 := (p.before hy p.data.n).trans_lt hy'
  refine ⟨p.endpoint h hx hb hf,p.atPoint h hx hb hf,?_,rfl,p.final_reading h⟩
  refine ⟨hw,h₁,⟨p.data.observations h⟩,p.before hy 0,
    p.data.index 0,p.face,p.first_charge hx,p.first_reading h hx,?_,hsq,hkin⟩
  change |((s.firstOperator hx p.face).mean (Seed.product P) 0 0).re+
    p.coeff/8*p.firstCharge| ≤ x.2.1^2*(K*N^(-δ))/6144
  rw [p.first_charge hx]
  exact hmean

end Projected
end Gauge
end Critical.Shield.Method.Vary
