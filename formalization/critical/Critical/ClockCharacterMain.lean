import Critical.ClockCharacterRatio

/-! Lipschitz estimates for the explicitly subtracted zero-mode profile. -/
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

theorem axis_change (hG : matrixCube G (1/8)) (hd : 0 ≤ d)
    (h : ∀ i j, |D i j-E i j| ≤ d) (k : Grid 4) :
    |axisValue D k-axisValue E k| ≤ 8*d*axisValue G k := by
  let v := periodicFrequency 1 k
  have hh (i j) : |D i j*v i*v j-E i j*v i*v j| ≤ d*(|v i| *|v j|) := by
    rw [← sub_mul,← sub_mul,abs_mul,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right (h i j) (by positivity)
  have he : |axisValue D k-axisValue E k| ≤ d*(∑ i, |v i|)^2 := by
    unfold axisValue matrixForm
    rw [← Finset.sum_sub_distrib,sq,Finset.sum_mul,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hh i j)
  have hs : (∑ i, |v i|)^2 ≤ 4*squareSum v := by
    simpa [squareSum,sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin 4 => (1:ℝ)) (fun i => |v i|)
  unfold axisValue at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_left hs hd,mul_le_mul_of_nonneg_left (hG.elliptic v).1 hd]

theorem interval {f : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b)
    (h : ∀ q ∈ Ioc (0:ℝ) a, |f q| ≤ b) :
    |∫ q in (0:ℝ)..a, f q| ≤ b := by
  have he (q : ℝ) (hq : q ∈ uIoc (0:ℝ) a) : ‖f q‖ ≤ b := by
    rw [uIoc_of_le ha] at hq
    rw [Real.norm_eq_abs]
    exact h q hq
  have hu := intervalIntegral.norm_integral_le_of_norm_le_const he
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg ha] at hu
  exact hu.trans (mul_le_of_le_one_right hb ha')

theorem cutoff_bound (hx : 0 ≤ x) : |cutoff x| ≤ 1 := by
  apply interval zero_le_one le_rfl zero_le_one
  intro u hu
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.1.le) hx

theorem half_bound (hx : 0 ≤ x) : |halfJ x| ≤ x := by
  rw [halfJ_eq]
  apply interval zero_le_one le_rfl hx
  intro q hq
  apply interval (by norm_num) (by norm_num) hx
  intro u hu
  have he : Real.exp (-(q*u)*x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg hq.1.le hu.1.le)) hx)
  rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_nonneg hx]
  exact (mul_le_of_le_one_right (by positivity) he).trans
    (mul_le_of_le_one_left hx (by rw [abs_le]; constructor <;> linarith only [hq.1,hq.2]))

def constantTerm (G D : KineticMatrix) (t b : ℝ) (k : Grid 4) :=
  Stable.damp G k t/(1+axisValue G k) *
    (1-profile G D (radiusTime t) b k)/radiusTime t

theorem constant_change (hG : matrixCube G (1/8)) (hd : 0 ≤ d)
    (h : ∀ i j, |D i j-E i j| ≤ d) (hm : |a-b| ≤ d) (k : Grid 4) (t : ℝ) :
    |constantTerm G D t a k - constantTerm G E t b k| ≤ 21*d := by
  let v := axisValue G k
  let y := arg G (radiusTime t) k
  have hv : 0 ≤ v := form_nonneg hG _
  have hx : 0 ≤ y := arg_nonneg hG (Mass.pos t) k
  have hp := Mass.pos t
  have hz : |2*(1-cutoff y)+3*halfJ y| ≤ 5*y := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (by norm_num : (0:ℝ) < 3)]
    linarith only [(cutoff_error hx).2,half_bound hx]
  have he : |(1-profile G D (radiusTime t) a k)-(1-profile G E (radiusTime t) b k)| ≤ 21*d*y := by
    have hu : |(b-a)*κ| ≤ d := by
      rw [abs_mul,abs_sub_comm,abs_of_pos κ_pos]
      exact (mul_le_of_le_one_right (abs_nonneg _) κ_le).trans hm
    have hh : |arg D (radiusTime t) k-arg E (radiusTime t) k| ≤ 8*d*y := by
      rw [arg,arg,← mul_sub,abs_mul,abs_of_pos hp]
      exact (mul_le_mul_of_nonneg_left (axis_change hG hd h k) hp.le).trans_eq
        (by unfold y arg axisValue; ring)
    rw [show (1-profile G D (radiusTime t) a k)-(1-profile G E (radiusTime t) b k) =
        (b-a)*κ*(2*(1-cutoff y)+3*halfJ y)+
        2*(arg D (radiusTime t) k-arg E (radiusTime t) k)*cutoff y by unfold Quadrature.profile y; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul (2*_),abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [mul_le_mul hu hz (abs_nonneg _) hd,mul_le_of_le_one_right
      (mul_nonneg zero_le_two (abs_nonneg (arg D (radiusTime t) k-arg E (radiusTime t) k)))
      (cutoff_bound hx),hh]
  have hd' : Stable.damp G k t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by exact div_nonneg hx (by norm_num)))
  have ht : 0 < 1+axisValue G k := add_pos_of_pos_of_nonneg zero_lt_one hv
  rw [constantTerm,constantTerm,← sub_div,← mul_sub,abs_div,abs_mul,abs_div,abs_of_pos hp,
    abs_of_pos ht,abs_of_pos (show 0 < Stable.damp G k t from Real.exp_pos _),
    div_le_iff₀ hp,div_mul_eq_mul_div,div_le_iff₀ ht]
  refine (mul_le_of_le_one_left (abs_nonneg _) hd').trans (he.trans ?_)
  change 21*d*(radiusTime t*axisValue G k) ≤ _
  linarith only [mul_nonneg hd hp.le]

end Critical.TwoLoop.Physical.Character
