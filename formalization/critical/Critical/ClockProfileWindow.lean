import Critical.ClockProfileResidual

/-! The logarithmic initial radius implies both the ordinary and fourth-power window constraints. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance profileWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def Located := Real.log N/200 ≤ p.beginTime+L ∧ p.beginTime+L ≤ Real.log N/32

theorem located (h : |p.beginTime+L - Real.log N/100| ≤ 1) (hn : 200 ≤ Real.log N) :
    p.Located := by
  constructor <;> linarith only [abs_le.mp h,hn]

theorem windows (hl : p.Located) :
    Window N (Real.exp (p.beginTime+L)) ∧ (Real.exp (p.beginTime+L)^2)^2 ≤ N^(1/8:ℝ) := by
  have hn := p.data.unit.trans p.data.large
  have hp := zero_lt_one.trans_le hn
  have hz := Real.log_nonneg hn
  rcases hl with ⟨hl,hu⟩
  refine ⟨⟨Real.one_le_exp_iff.mpr (by linarith only [hl,hz]),?_,?_⟩,?_⟩
  · rw [Real.rpow_def_of_pos hp,← Real.exp_nat_mul,Real.exp_le_exp]
    norm_num
    linarith only [hl]
  · rw [← Real.exp_nat_mul,← Real.log_le_log_iff (Real.exp_pos _) hp,Real.log_exp]
    norm_num
    linarith only [hu,hz]
  · rw [Real.rpow_def_of_pos hp,← pow_mul,← Real.exp_nat_mul,Real.exp_le_exp]
    norm_num
    linarith only [hu]

def CenteredSquare (hx : Trajectory.Body.Safe β J L x) : Prop :=
  let b := s.firstOperator hx p.face
  let F := probeValue (remainder φ (Seed.copy W 0) (record s.pos x).i b x.2.1 x.1)
  (∫ z, ‖Trajectory.centeredRead (Seed.product P) (F 0) z‖^2 ∂π₀) <
    x.2.1^2*(x.2.1^2*N^(-δ)/16384)^2

theorem initial_of_square (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hj : 0 ≤ J) :
    ∀ᶠ N in atTop, ∀ {K L R A δ y : ℝ} {s : Gauge W φ m B L} {x : State}
      (hx : Trajectory.Body.Safe β J L x) (p : s.Projected x K N δ),
      N ≤ L → L ≤ 2*N → 8 ≤ p.C → p.data.ω ≤ 1 → δ ≤ 1/100 →
      Inward (s.sample x) P R A → Through (s.sample x) P y R →
      p.Stopped y → p.Ready → p.Located → p.CenteredSquare hx → p.Initial hx := by
  filter_upwards [initial_of_residual W φ m B J hj] with N he
  intro K L R A δ y s x hx p hl hu hc hω hd hw hv hy h ht hr
  exact he hx p hl hu hc hω hd hw hv hy h ⟨(p.windows ht).1,(p.windows ht).2,hr⟩

end Projected
end Gauge
end Critical.Shield.Method.Vary
