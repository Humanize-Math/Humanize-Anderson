import PaperAlignment.PowerMicroBare
import PaperAlignment.PowerMicroInitial

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Tangent.Even
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem bare_mass {x : State} (h : s.Room (-A,x,0)) (hx : Trajectory.Body.Safe β J A x) :
    |h.data.c-1| < J*(FixedMass.coupling h.data.i.strength h.data.i.ε)^2/h.data.i.ε^2 := by
  have he {M : ℝ} (hp : 0 < M) (he : M = A) :
      |(record hp x).c-1| < J*(record hp x).g^2/(record hp x).i.ε^2 := by
    subst M
    obtain ⟨hc,hg,_⟩ := values hp x hx.toInside
    rw [hc,hg,record_scale]
    exact hx.bound
  exact he h.pos (neg_neg A)

def barePrice (n : ℕ) (D J : ℝ) := 8*Real.sqrt (2*n)*D + 64*J

theorem bare_price {x : State} (h : s.Room (-A,x,0)) (hx : Trajectory.Body.Safe β J A x)
    (n : ℕ) {D : ℝ} (hD : 0 ≤ D) (hJ : 0 ≤ J) (ha : 1 ≤ A) :
    |FixedMass.coupling h.data.i.strength h.data.i.ε| *(Real.sqrt (2*n)*(D/h.data.i.ε^2)) +
      |h.data.c-1| ≤ barePrice n D J/(Real.sqrt A*s.startTime) := by
  have hp := s.pos
  have hL : h.data.i.length = A := by rw [data,record_length]; simp
  have hc : ‖FixedMass.coupling h.data.i.strength h.data.i.ε‖ ≤ 8/Real.sqrt A := by
    rw [FixedMass.coupling,show logCutoff h.data.i.ε = A from hL,Real.norm_of_nonneg
      (div_nonneg h.data.i.coupling_pos.le (Real.sqrt_nonneg _))]
    exact div_le_div_of_nonneg_right (h.data.size.strength.trans
      (by linarith only [Real.pi_le_four])) (Real.sqrt_nonneg _)
  have hcut : h.data.i.ε = Real.exp (-A) := by rw [data,record_scale]; simp
  have hb : s.startTime ≤ h.data.i.ε^2 := by
    have hh := micro_sq_le (by norm_num : (0:ℝ) ≤ 2+1) (s.start 0).hb
      (record s.pos (0:State)).i
    rw [record_scale] at hh
    rw [hcut]
    exact hh
  rw [Real.norm_eq_abs] at hc
  have hs : 1 ≤ Real.sqrt A := Real.one_le_sqrt.mpr ha
  have hg := hc.trans (div_le_self (by norm_num) hs)
  have he := mul_le_mul hg hc (abs_nonneg _) (by norm_num)
  rw [← sq,sq_abs] at he
  refine (add_le_add (mul_le_mul_of_nonneg_right hc (by positivity))
    ((h.bare_mass hx).le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left he hJ) (sq_nonneg _)))).trans ?_
  have h₀ := s.startTime_pos
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left
    (by unfold barePrice; positivity) (by positivity)
    (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg A)))
  unfold barePrice
  ring

theorem bare_bound {x : State} (h : s.Room (-A,x,0)) (hx : Trajectory.Body.Safe β J A x)
    {n : ℕ} (hn : n ≠ 0) {D : ℝ} (hD : 0 ≤ D) (hJ : 0 ≤ J) (ha : 1 ≤ A)
    (hd : ∀ y, ‖initialNoiseTest φ h.data.i.positive y‖ ≤ D/h.data.i.ε^2) (u : UV) :
    Bound ν₀ (2*n) (fun z => s.potentialAt 0 (-A,x,0) z u)
      (‖u‖*(barePrice n D J/(Real.sqrt A*s.startTime))) := by
  have hh := initialBound W φ h.data.i hn (s.start 0).hb.le hd (h.data.c-1) u
  have hm := (s.potential_meas 0 (-A,x,0))
  refine (hh.mono (mul_le_mul_of_nonneg_left (h.bare_price hx n hD hJ ha) (norm_nonneg _))).major
    (((show Continuous (fun T : Op => T u) from continuous_id.clm_apply continuous_const).comp_stronglyMeasurable
      hm).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [h.bare_zero,ContinuousLinearMap.neg_apply,norm_neg]
  exact le_rfl
end Critical.Shield.Method.Vary.Gauge.Room
end
