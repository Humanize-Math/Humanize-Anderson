import Critical.ClockProfileSingle

/-! The trace estimate in the genuine initial heat window, uniformly over gauges. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance profileAxesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open TwoLoop.Return.Difference
variable {G : KineticMatrix}


theorem first_trace (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hj : 0 ≤ J) :
    ∀ᶠ N in atTop, ∀ {L R A y t : ℝ} {s : Gauge W φ m B L} {x : State}
      (hx : Trajectory.Body.Safe β J L x) {j : ℕ} (ht : Face (s.sample x) t j),
      N ≤ L → Inward (s.sample x) P R A → Through (s.sample x) P y R → t ≤ y →
      Window N (Real.exp (t+L)) → (Real.exp (t+L)^2)^2 ≤ N^(1/8:ℝ) →
      |(measuredMatrix (Seed.product P) (probeValue (s.firstOperator hx ht).field)).trace| ≤
        512/N := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (m.physical_kinetic W φ q B 2 J hj)
  obtain ⟨C,_,hc⟩ := uniform_probes φ
  obtain ⟨_,_,hf⟩ := TwoLoop.Return.covariance_bound φ
  have hδ : 0 < (1:ℝ)/100 := by norm_num
  have h₀ := (tendsto_rpow_neg_atTop hδ).const_mul C
  rw [mul_zero] at h₀
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (4*φ.radius),hc,h₀.eventually (gt_mem_nhds zero_lt_one)]
    with N hN hn hr hp hC
  intro L R A y t s x hx j hface hl hw hv hy h₁ h₂
  let b := s.firstOperator hx hface
  let p := record s.pos x
  let i := p.i
  have hn' : 1 ≤ N := by linarith only [hn]
  have hkin := Trajectory.Body.principal s.pos x hx s.large
  have hh := ht L (hN.trans hl) p (s.mesh x) (s.start x) (s.fits_at x) hkin s.step
    ((s.mesh x).onArc hface.bound hface.inside) (K := 1) (M := N) (δ := 1/100)
    (s.sample_clock hx) (prior_cost hw hv hface hy)
  obtain ⟨hc₀,hg,hG⟩ := values s.pos x hx.toInside
  have h₃ : |p.c-1| ≤ J*p.g^2/i.ε^2 := by
    unfold i p
    rw [hc₀,hg,record_scale]
    exact hx.bound.le
  have he : b.S = i.ε^2 * Real.exp (t+L)^2 := by
    unfold i p
    rw [record_scale,← mul_pow,← Real.exp_add,show -L+(t+L)=t by ring]
    change Real.exp (- -t)^2 = _
    rw [neg_neg]
  have hi : i.ε^2 ≤ b.S := by
    rw [he]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ h₁.positive)
  have he' : b.S^2/i.ε^4 ≤ L^(1/8:ℝ) := by
    rw [he,mul_pow,← pow_mul,show (2:ℕ)*2=4 by decide,mul_div_cancel_left₀ _
      (pow_ne_zero 4 i.positive.ne')]
    exact h₂.trans (Real.rpow_le_rpow (by linarith only [hn]) hl (by norm_num))
  have hz := hh h₃ hn' hl le_rfl hδ le_rfl hi he'
  have hu : N ≤ Real.exp L := by linarith only [Real.add_one_le_exp L,hl]
  have hsum : Summable (TwoLoop.Return.covariance φ i.ε) := by
    unfold i p
    rw [record_scale,Real.exp_neg]
    exact (hf (hn.trans hu) (hr.trans hu)).1
  have hQ : matrixCube p.G (2/Real.sqrt N) := by
    rw [show p.G = Trajectory.Body.G x from hG]
    apply Trajectory.Body.cube
    refine hx.small.trans ?_
    have : 0 < N := zero_lt_one.trans_le hn'
    gcongr
    norm_num
  have hprobes := hp hl h₁ h₂ (le_refl ((1:ℝ)/100)) hQ
  rw [← record_scale s.pos x,show Real.exp (2*t) = b.S by
    change Real.exp (2*t) = Real.exp (- -t)^2
    rw [neg_neg,sq,← Real.exp_add,two_mul]] at hprobes
  have hcost := div_nonneg q.setup.bound (micro_pos (s.start x).hl (s.start x).hb p.i).le
  refine point_trace (c:=p.c) φ (Seed.copy W 0) p.i b (matrixCube_of_upper p.symm p.cube)
    rfl hcost (m.reached_uniform W φ q p (s.mesh x) (s.start x) (s.fits_at x) hkin
      hface.bound) hsum hprobes hC.le ((Charge.point_rates p).2.trans ?_) ?_
  · have : 0 < N := zero_lt_one.trans_le hn'
    gcongr
  intro l
  refine (hz l l).le.trans ?_
  have hpow : N^(-((1:ℝ)/100)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn' (neg_nonpos.mpr hδ.le)
  linarith only [mul_le_mul_of_nonneg_left hpow (sq_nonneg p.g),sq_nonneg p.g]

end Gauge
end Critical.Shield.Method.Vary
