import Critical.BornPrefix

/-! Initial readings on the common physical mesh. The residual tests
use the contact at the actual first time of the endpoint. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance bornLookFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def firstOperator (s : Gauge W φ m B L) (hx : Trajectory.Body.Safe β J L x)
    {j : ℕ} (hj : Face (s.sample x) t j) :=
  m.physicalContact W φ q (record s.pos x) (s.mesh x) (s.start x)
    ((s.mesh x).onArc hj.bound hj.inside) (s.fits_at x)
    (Trajectory.Body.principal s.pos x hx s.large) s.step

def InitialAt (s : Gauge W φ m B L) (hx : Trajectory.Body.Safe β J L x)
    (e : TwoLoop.Endpoint) (K N δ y : ℝ) :=
  Window N (Real.exp (e.run.time 0 + e.L)) ∧
  (Real.exp (e.run.time 0 + e.L)^2)^2 ≤ N^(1/8:ℝ) ∧
  Nonempty (e.run.Observations K N δ) ∧
  e.run.time 0 ≤ y ∧
  ∃ (j : ℕ) (hj : Face (s.sample x) (e.run.time 0) j),
    let b := s.firstOperator hx hj
    let F := probeValue (remainder φ (Seed.copy W 0) (record s.pos x).i b x.2.1 x.1)
    e.b₀ = ProbabilityTheory.variance (Alarm.Kernel.constant b.field) π₀ ∧
    e.run.value 0 = Real.sqrt
      (Trajectory.Body.G x+measuredMatrix (Seed.product P) (probeValue b.field)).det/(d₀*e.b₀) ∧
    |(b.mean (Seed.product P) 0 0).re+e.D/8*e.b₀| ≤ e.q*(K*N^(-δ))/6144 ∧
    (∫ z, ‖Trajectory.centeredRead (Seed.product P) (F 0) z‖^2 ∂π₀) < e.q*(e.q*N^(-δ)/16384)^2 ∧
    (∀ l j, |cosine (Seed.product P) F l j| < e.q*(K*N^(-δ))/4096/2)

theorem initial_readings (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hj : 0 ≤ J) :
    ∀ᶠ N in atTop, ∀ {L K δ R A y : ℝ} (s : Gauge W φ m B L) {x : State}
      (hx : Trajectory.Body.Safe β J L x) {e : TwoLoop.Endpoint},
      N ≤ L → 1 ≤ K → 0 < δ → δ ≤ 1/100 →
      Inward (s.sample x) P R A → Through (s.sample x) P y R →
      AtPoint e L x → s.InitialAt hx e K N δ y →
      OperatorReading φ (Seed.copy W 0) e x K N δ := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (m.physical_reading W φ q B 2 J hj)
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (1:ℝ)] with N hN hn
  intro L K δ R A y s x hx e hl hk hd hd' hw hv he h
  obtain ⟨h₁,h₂,ho,hy,j,hj',hb,hm,hu,hs,hc⟩ := h
  have hp := Trajectory.Body.principal s.pos x hx s.large
  have hh := ht L (hN.trans hl) _ (s.mesh x) (s.start x) (s.fits_at x) hp s.step
    ((s.mesh x).onArc hj'.bound hj'.inside) (K := K) (M := N) (δ := δ) (s.sample_clock hx)
    (prior_cost hw hv hj' hy)
  obtain ⟨hc₀,hg,hG⟩ := values s.pos x hx.toInside
  have h₀ : |(record s.pos x).c-1| ≤ J*(record s.pos x).g^2/(record s.pos x).i.ε^2 := by
    rw [hc₀,hg,record_scale]
    exact hx.bound.le
  have he' : e.microscopicSquare = (s.firstOperator hx hj').S := by
    change Real.exp (2*e.run.time 0) = Real.exp (- -(e.run.time 0))^2
    rw [neg_neg,sq,← Real.exp_add,two_mul]
  refine hh h₀ hn hl hk hd hd' e x hc₀.symm hg.symm (he.variance.trans (congrArg (·^2) hg.symm))
    he' hb hu ?_ ?_ h₁ h₂ ?_ ?_ hm ho
  · rw [hg,hc₀]; exact hs
  · rw [hg,hc₀]; exact hc
  · rw [record_scale,he.length]
  · rw [hG]
    have hn' := zero_lt_one.trans_le hn
    apply Trajectory.Body.cube
    exact hx.small.trans ((one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn')
      (Real.sqrt_le_sqrt hl)).trans (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)))

end Gauge
end Critical.Shield.Method.Vary
