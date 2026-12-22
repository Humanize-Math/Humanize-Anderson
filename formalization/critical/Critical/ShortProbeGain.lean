import Critical.ShortProbeDecay
import Critical.JointOffModulus

/-! Any physical heat kernel bound on a polynomial neighborhood
extends to a weighted global one for the same localized input. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

namespace Probe
open Shield.Alarm.Mass
open Shield.Alarm.OffBall

local notation "μ₀" => (volume : Measure UnitTorus)
variable {w : ℝ} (hw : 0 < w) (z : Record.Box)

open OffBall.Source
variable {A b c N : ℝ} {V : UnitTorusOperator}

def cost (N : ℝ) := N^(-499/1000:ℝ)
def peak (N : ℝ) := N^(-999/2000:ℝ)

def Low (hw : 0 < w) (N : ℝ) (V : UnitTorusOperator) : Prop :=
  ∀ u : UnitTorus, dist u 0 ≤ 2*N^4*w → ∀ v, w^6*‖physicalHeatSmoothedKernel
    (smoothing_pos hw) V (u,v)‖ ≤ peak N

def Bound (hw : 0 < w) (A c : ℝ) (y : UnitTorus) (V : UnitTorusOperator) : Prop :=
  ∀ u v : UnitTorus, w^6*‖physicalHeatSmoothedKernel (smoothing_pos hw) V (u,v)‖ ≤
    A * Real.exp (-c*(dist u v/w)+c*(dist y v/w))

theorem ordinary (ha : 0 ≤ A) (hc : 0 < c) (hb : c ≤ b)
    (hk : KernelCost (smoothing_pos hw) w A b V) (y : UnitTorus) : Bound hw A c y V := by
  intro u v
  refine (hk u v).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha)
  exact (mul_le_mul_of_nonneg_right (neg_le_neg hb)
    (by positivity : 0 ≤ dist u v/w)).trans (le_add_of_nonneg_right (by positivity))

private theorem gain {U r t : ℝ} (ha : 0 ≤ A) (hc : 0 < c) (hb : 2001*c ≤ b)
    (hn : 1 ≤ N) (hr : 0 ≤ r) (ht : 0 ≤ t) (h : U ≤ A*Real.exp (-b*r))
    (hs : U ≤ peak N) :
    U ≤ (1+A)*cost N*Real.exp (-c*r+c*t) := by
  have hp := zero_lt_one.trans_le hn
  by_cases hh : c*r ≤ Real.log N/2000
  · have h₀ := mul_nonneg hc.le ht
    refine hs.trans ?_
    have he : peak N ≤ cost N*Real.exp (-c*r+c*t) := by
      unfold peak cost
      rw [Real.rpow_def_of_pos hp,Real.rpow_def_of_pos hp,← Real.exp_add,Real.exp_le_exp]
      linarith only [hh,h₀]
    exact he.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (Real.rpow_pos_of_pos hp _).le (by linarith only [ha]))
      (Real.exp_pos _).le)
  refine h.trans ?_
  have h₀ := mul_nonneg hc.le ht
  have he : Real.exp (-b*r) ≤ cost N*Real.exp (-c*r+c*t) := by
    rw [cost,Real.rpow_def_of_pos hp,← Real.exp_add,Real.exp_le_exp]
    linarith only [hh,h₀,Real.log_nonneg hn,mul_le_mul_of_nonneg_right hb hr]
  rw [mul_assoc]
  exact mul_le_mul (by linarith only [ha]) he (Real.exp_pos _).le (by positivity)

theorem local_gain (ha : 0 ≤ A) (hc : 0 < c) (hb : 2001*c ≤ b)
    (hn : 1 ≤ N) (hn' : Real.log N ≤ c*N^4)
    (hk : KernelCost (smoothing_pos hw) w A b V) (hs : Low hw N V)
    {y : UnitTorus} (hy : y ∈ middleBall N w) :
    Bound hw ((1+A)*cost N) c y V := by
  intro u v
  by_cases hh : dist u 0 ≤ 2*N^4*w
  · exact gain ha hc hb hn (by positivity) (by positivity) (hk u v) (hs u hh v)
  have he : N^4 ≤ dist u v/w + dist y v/w := by
    rw [← add_div,le_div_iff₀ hw]
    have hl : dist y 0 ≤ N^4*w := hy
    linarith only [hh,hl,dist_triangle u v y,dist_triangle u y 0,dist_comm y v]
  have h₀ := hn'.trans (mul_le_mul_of_nonneg_left he hc.le)
  have hp := zero_lt_one.trans_le hn
  have ht : Real.exp (-b*(dist u v/w)) ≤
      cost N*Real.exp (-c*(dist u v/w)+c*(dist y v/w)) := by
    rw [cost,Real.rpow_def_of_pos hp,← Real.exp_add,Real.exp_le_exp]
    have h₁ : 2*c ≤ b := by linarith only [hb,hc]
    linarith only [h₀,Real.log_nonneg hn,
      mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ dist u v/w)]
  rw [mul_assoc]
  exact (hk u v).trans (mul_le_mul (by linarith only [ha]) ht (Real.exp_pos _).le (by positivity))

end Probe
end Critical.ShortTest.ShortAt
