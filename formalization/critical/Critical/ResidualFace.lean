import Critical.ClockProfileTrimTests
import Critical.ResidualPhysical

/-! Initial centered variance for both ends of a physical strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance rsFaceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



theorem residual_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hj : 0 ≤ J) : ResidualWindow W φ m B J := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (m.physical_square W φ q hprof B 2 J hj)
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (1:ℝ)] with N hN hn
  intro K L R A δ y s x hx p hl _ _ hd hd' hw hv hy h₁ h₂
  refine ⟨h₁,h₂,?_⟩
  let b := s.firstOperator hx p.face
  let i := (record s.pos x).i
  have hp := Trajectory.Body.principal s.pos x hx s.large
  have hh := ht L (hN.trans hl) _ (s.mesh x) (s.start x) (s.fits_at x) hp s.step
    ((s.mesh x).onArc p.face.bound p.face.inside) (M := N) (δ := δ) (s.sample_clock hx)
    (prior_cost hw hv p.face (p.before hy 0))
  obtain ⟨hc₀,hg,_⟩ := values s.pos x hx.toInside
  have h₀ : |(record s.pos x).c-1| ≤ J*(record s.pos x).g^2/(record s.pos x).i.ε^2 := by
    rw [hc₀,hg,record_scale]
    exact hx.bound.le
  have he : b.S = i.ε^2 * Real.exp (p.beginTime+L)^2 := by
    unfold i
    rw [record_scale,← mul_pow,← Real.exp_add,show -L+(p.beginTime+L)=p.beginTime by ring]
    change Real.exp (- -p.beginTime)^2 = _
    rw [neg_neg]
  have hi : i.ε^2 ≤ b.S := by
    rw [he]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ h₁.positive)
  have he' : b.S^2/i.ε^4 ≤ L^(1/8:ℝ) := by
    rw [he,mul_pow,← pow_mul,show (2:ℕ)*2=4 by decide,mul_div_cancel_left₀ _
      (pow_ne_zero 4 i.positive.ne')]
    exact h₂.trans (Real.rpow_le_rpow (by linarith only [hn]) hl (by norm_num))
  have hz := hh h₀ hn hl hd hd' hi he'
  rw [hg,hc₀] at hz
  exact hz

end Projected
end Gauge
end Critical.Shield.Method.Vary
