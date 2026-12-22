import Critical.ClockBinarySplit

/-! The mixed channel is Lipschitz in matrix and density, with an angular gain at zero. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000


open Quadrature Return.Difference

variable {G : KineticMatrix} {k : Grid 4} {x : ℝ}



variable {D E : KineticMatrix} {a b d t : ℝ}

namespace Diagonal
def leg (G D : KineticMatrix) (t b : ℝ) (k : Grid 4) :=
  Stable.damp G k t/(1+axisValue G k) *
    (1-(1+pairCorrection G D (radiusTime t) b 2 k))/radiusTime t

theorem leg_change (hG : matrixCube G (1/8)) (hd : 0 ≤ d)
    (h : ∀ i j, |D i j-E i j| ≤ d) (hm : |a-b| ≤ d) (k : Grid 4) (t : ℝ) :
    |leg G D t a k - leg G E t b k| ≤ 21*d := by
  let v := axisValue G k
  let y := arg G (radiusTime t) k
  have hv : 0 ≤ v := form_nonneg hG _
  have hx : 0 ≤ y := arg_nonneg hG (Mass.pos t) k
  have hp := Mass.pos t
  have hz : |2*(1-cutoff y)+2*halfJ y| ≤ 5*y := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [(cutoff_error hx).2,half_bound hx,hx]
  have he : |(1-(1+pairCorrection G D (radiusTime t) a 2 k))-(1-(1+pairCorrection G E (radiusTime t) b 2 k))| ≤ 21*d*y := by
    have hu : |(b-a)*κ| ≤ d := by
      rw [abs_mul,abs_sub_comm,abs_of_pos κ_pos]
      exact (mul_le_of_le_one_right (abs_nonneg _) κ_le).trans hm
    have hh : |arg D (radiusTime t) k-arg E (radiusTime t) k| ≤ 8*d*y := by
      rw [arg,arg,← mul_sub,abs_mul,abs_of_pos hp]
      exact (mul_le_mul_of_nonneg_left (axis_change hG hd h k) hp.le).trans_eq
        (by unfold y arg axisValue; ring)
    rw [show (1-(1+pairCorrection G D (radiusTime t) a 2 k))-(1-(1+pairCorrection G E (radiusTime t) b 2 k)) =
        (b-a)*κ*(2*(1-cutoff y)+2*halfJ y)+
        2*(arg D (radiusTime t) k-arg E (radiusTime t) k)*cutoff y by unfold pairCorrection y; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul (2*_),abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [mul_le_mul hu hz (abs_nonneg _) hd,mul_le_of_le_one_right
      (mul_nonneg zero_le_two (abs_nonneg (arg D (radiusTime t) k-arg E (radiusTime t) k)))
      (cutoff_bound hx),hh]
  have hd' : Stable.damp G k t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by exact div_nonneg hx (by norm_num)))
  have ht : 0 < 1+axisValue G k := add_pos_of_pos_of_nonneg zero_lt_one hv
  rw [leg,leg,← sub_div,← mul_sub,abs_div,abs_mul,abs_div,abs_of_pos hp,
    abs_of_pos ht,abs_of_pos (show 0 < Stable.damp G k t from Real.exp_pos _),
    div_le_iff₀ hp,div_mul_eq_mul_div,div_le_iff₀ ht]
  refine (mul_le_of_le_one_left (abs_nonneg _) hd').trans (he.trans ?_)
  change 21*d*(radiusTime t*axisValue G k) ≤ _
  linarith only [mul_nonneg hd hp.le]


theorem leg_bound (hG : matrixCube G (1/8)) (hd : 0 ≤ d)
    (h : ∀ i j, |D i j| ≤ d) (hm : |a| ≤ d) (k : Grid 4) (t : ℝ) :
    |leg G D t a k| ≤ 21*d := by
  have he : ∀ i j, |D i j-(0:KineticMatrix) i j| ≤ d := by simpa using h
  have hb : |a-0| ≤ d := by simpa using hm
  have hh := leg_change hG hd he hb k t
  rwa [show leg G 0 t 0 k = 0 by simp [leg,pairCorrection,arg,matrixForm],sub_zero] at hh

variable {U : Ends (Fin 2) → ℂ} {H : ℝ}
theorem angular (h : Bounds U x H) (hG : matrixCube G (1/8)) (k : Grid 4) :
    Stable.damp G k x/(1+axisValue G k)*‖∫ z, Diagonal.flip x k z*U z‖ ≤ radiusTime x*H := by
  obtain ⟨a,K,J,ha,hK,hJ,hy,hc,hb⟩ := h.rate
  have hk : 0 ≤ axisValue G k := form_nonneg hG _
  have hn : 0 ≤ allowance := by linarith only [allowance_lo]
  have hd : 0 ≤ Stable.damp G k x := (Real.exp_pos _).le
  refine le_trans (price_pair ha hK (by positivity) hn hy ?_ hc)
    (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hb) (Mass.pos _).le)
  · intro z
    refine ⟨(0,false),(0,true),?_⟩
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    refine (damp_test hG k x (edge z)).trans ?_
    rw [mul_right_comm allowance]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [allowance_lo,hk,mul_le_mul_of_nonneg_right allowance_lo hk])
      (add_nonneg (Mass.pos _).le (sq_nonneg _))
  · unfold fee
    ring

end Diagonal
end Critical.TwoLoop.Physical.Character
