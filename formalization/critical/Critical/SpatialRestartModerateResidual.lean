import Critical.SpatialRestartModeratePrices
import Critical.SpatialRestartModerateProjection
import Critical.SpatialRestartModerateMean
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance moderateResidualFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set

open OffBall Force

private theorem floor_log {f D : ℝ} (hf : 0 < f) (hD : 0 ≤ D) :
    ∀ᶠ N in atTop, D*(1+Real.log N) ≤ 4*D*(1+|Real.log (roughThreshold f N 4)|) := by
  have hh := (tendsto_coarse_logPower_mul_rpow 4
    (by norm_num : (1:ℝ)/4 ≤ 1/4)).const_mul f
  rw [mul_zero] at hh
  filter_upwards [hh.eventually_le_const zero_lt_one,
    eventually_ge_atTop (1:ℝ)] with N hm hn
  have hp := zero_lt_one.trans_le hn
  have hs : roughThreshold f N 4 ≤ N^(-(1/4):ℝ) := by
    refine le_trans ?_ (mul_le_of_le_one_left (Real.rpow_nonneg hp.le (-((1:ℝ)/4))) hm)
    rw [mul_assoc f,mul_assoc ((1+Real.log N)^4),← Real.rpow_add hp]
    unfold roughThreshold
    rw [show -(1/4:ℝ) + -(1/4) = -1/2 by ring]
    exact le_of_eq (by ring)
  have he := Real.log_le_log (threshold hf hn) hs
  rw [Real.log_rpow hp] at he
  rw [mul_comm (4:ℝ) D,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hD
  linarith only [he, neg_le_abs (Real.log (roughThreshold f N 4))]

private theorem residual_payment {f : ℝ} (hf : 0 < f) :
    ∀ᶠ N : ℝ in atTop, (4+8*countFactor q)*(1+Real.log N)*
        Real.exp (-(2*1*N*(roughThreshold f N 4)^2)) ≤ 1/N^100 := by
  filter_upwards [Spatial.Quartic.point_tail hf (by norm_num : (0:ℝ)<2*1),
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4+8*countFactor q)] with N he hn hc
  have hp := zero_lt_one.trans_le hn
  have hl : 1 + Real.log N ≤ N := by linarith only [Real.log_le_sub_one_of_pos hp]
  have hu : 0 ≤ 1 + Real.log N := add_nonneg zero_le_one (Real.log_nonneg hn)
  have hv := (mul_le_mul hc hl hu hp.le).trans (show N*N ≤ N^10 by
    rw [← sq]; exact pow_le_pow_right₀ hn (by decide))
  refine (mul_le_mul_of_nonneg_right hv (Real.exp_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_)
  rw [show N^110=N^10*N^100 by rw [←pow_add]]
  field_simp

theorem moderate_residual (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (e : TailRange) (hm : m.Profiles) (hmv : MovingProbes m)
    (hl : 0 ≤ L+1) (hb : 0 < B) (he : e.z ≤ 1) {D : ℝ} (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop,
      ∀ {a : Course (Space Ω) m}, a.i.length = N → AdmissibleRecord W φ q m L B J a →
      ∀ {j}, j ≤ a.r.k → priorSafe a P j → ∀ {rates}, Past a P j rates e K →
      ∀ {x}, x ∈ a.r.arc j → ∀ s : PointCut a j x,
      ∀ u v : UnitTorus, dist u v / Real.exp x ≤ D*(1+Real.log N) →
        (supply P).real {ω | moderateFloor N/4 < |s.residual W φ u v ω|} ≤ 1/N^100 := by
  obtain ⟨K₀,h₀,h⟩ := moderate_flow_cost W φ m L B J e hm hmv hl hb he zero_lt_one
  let K := max K₀ (4*D)
  have hK : 0 < K := h₀.trans_le (le_max_left _ _)
  obtain ⟨u,hu,h₁⟩ := moderate_initial W φ m J hl hb hm hmv zero_lt_one e.strength hK.le
  have h₃ := moderate_jump_cost W φ m J hl hb hm hmv zero_lt_one e.strength hK.le
  refine ⟨K,hK,?_⟩
  filter_upwards [h₁,h K (le_max_left _ _),h₃,
    (tendsto_roughThreshold_atTop_zero e.f 4).eventually_le_const (lt_min hu e.top),
    eventually_ge_atTop (1:ℝ),floor_log e.strength hD,
    residual_payment (q:=q) e.strength] with N h₁' h₂' h₃' hu' hn hs' hp
  intro a ha ho j hj hs rates past x hx s y t ht
  subst N
  let z := roughThreshold e.f a.i.length 4
  let w := moderateFloor a.i.length
  have hw : 0 < w := by have := a.i.length_pos;unfold w moderateFloor;positivity
  have hdist : dist y t / Real.exp x ≤ K*(1+|Real.log z|) :=
    (ht.trans hs').trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨hu₁,hu₂⟩ := le_min_iff.mp hu'
  let d := (z/w)^2
  have heq : 2*d*a.i.length*w^2 = 2*1*a.i.length*z^2 := by
    unfold d
    field_simp
    ring
  have hpay : Charges s W φ y t w d := by
    constructor
    · rw [heq]
      exact h₁' rfl ho hx s rfl hu₁ (hu₂.trans he) y t hdist
    · intro i hi
      rw [heq]
      exact h₂' rfl ho hj hs past hx s rfl hu₂ y t hdist i hi
    · intro i hi
      rw [heq]
      exact h₃' rfl ho hj hs hx s rfl (hu₂.trans he) y t hdist i hi
  refine (hpay.paid hw hn hj hx).trans ?_
  rw [heq]
  exact hp

end PointCut
end Critical.Shield.Method
