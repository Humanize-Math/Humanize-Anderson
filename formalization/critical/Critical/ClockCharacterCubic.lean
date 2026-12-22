import Critical.ClockCharacterAngle

/-! The ten cubic heat integrals and both running coefficients are Lipschitz after damping. -/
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


theorem e_bound (hx : 0 ≤ arg G x k) (ha : 1 ≤ a) : |eRaw G k a x| ≤ 1 := by
  rw [eRaw,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr ha) hx)

theorem k_bound (hx : 0 ≤ arg G x k) (ha : 1 ≤ a) : |kRaw G k a x| ≤ 1 := by
  apply interval zero_le_one le_rfl zero_le_one
  intro u hu
  exact e_bound hx (le_add_of_le_of_nonneg ha hu.1.le)

theorem j_bound (hx : 0 ≤ arg G x k) (ha : 1 ≤ a) :
    |jRaw G k a x| ≤ arg G x k := by
  apply interval zero_le_one le_rfl hx
  intro q hq
  apply interval (by norm_num) (by norm_num) hx
  intro u hu
  rw [xRaw,abs_mul,abs_mul,abs_of_nonneg hx]
  have he := e_bound hx (le_add_of_le_of_nonneg ha (mul_nonneg hu.1.le hq.1.le))
  exact (mul_le_of_le_one_left (by positivity)
    (show |q-1| ≤ 1 by rw [abs_le]; constructor <;> linarith only [hq.1,hq.2])).trans
    (mul_le_of_le_one_right hx he)

theorem entry_bound (hx : 0 ≤ arg G x k) (a b c e : ℝ) :
    |entryRaw G k a b c e x| ≤ 1 := by
  apply interval zero_le_one le_rfl zero_le_one
  intro u _
  apply interval zero_le_one le_rfl zero_le_one
  intro v _
  have hp := pivot_ge b e u v
  have he := e_bound hx (ratio_ge a b c e u v)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 1/(pivot b e u v)^2 by positivity)]
  exact mul_le_one₀ ((one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hp)).trans_eq
    (by norm_num)) (abs_nonneg _) he

theorem trees_bound (hx : 0 ≤ arg G x k) : |treesRaw G k x| ≤ 216 := by
  have he (a b c d) := abs_le.mp (entry_bound hx a b c d)
  unfold treesRaw
  rw [abs_le]
  constructor <;> linarith only [he 0 0 0 0,he 0 0 0 1,he 0 0 1 0,he 0 0 1 1,he 0 1 1 0,
    he 1 0 1 0,he 0 1 0 1,he 1 1 1 1,he 0 1 1 1,he 1 0 1 1]

theorem main_bound (hx : 0 ≤ arg G x k) : |mainRaw G k x| ≤ 400+30*arg G x k := by
  rw [mainRaw,abs_mul,abs_of_pos κ_pos]
  refine (mul_le_of_le_one_left (abs_nonneg _) κ_le).trans ?_
  unfold pairRaw
  rw [abs_le]
  constructor <;> linarith only [hx,abs_le.mp (trees_bound hx),abs_le.mp (k_bound hx le_rfl),
    abs_le.mp (k_bound hx one_le_two),abs_le.mp (e_bound hx le_rfl),abs_le.mp (e_bound hx one_le_two),
    abs_le.mp (j_bound hx le_rfl),abs_le.mp (j_bound hx one_le_two)]

theorem kinetic_bound (hx : 0 ≤ arg G x k) (hp : 0 ≤ x) :
    |kineticRaw G k x| ≤ 32*x := by
  have hh {f : ℝ} (hf : |f| ≤ 1) : -x ≤ x*f ∧ x*f ≤ x := by
    exact abs_le.mp (by rw [abs_mul,abs_of_nonneg hp]; exact mul_le_of_le_one_right hp hf)
  rw [kineticRaw,abs_le]
  constructor <;> linarith only [hh (k_bound hx le_rfl),hh (k_bound hx one_le_two),
    hh (e_bound hx one_le_two)]

theorem scaled_bounds (hG : matrixCube G (1/8)) (ht : 0 < t) (k : Grid 4) :
    |scaled (mainRaw G k) t| ≤ 400+30*arg G t k ∧ |scaled (kineticRaw G k) t| ≤ 32*t := by
  have hv := arg_nonneg hG ht k
  constructor
  · apply interval zero_le_one le_rfl (by positivity)
    intro q hq
    refine (main_bound (arg_nonneg hG (mul_pos hq.1 ht) k)).trans ?_
    have he := mul_le_of_le_one_left hv hq.2
    unfold arg at he ⊢
    linarith only [he]
  · apply interval zero_le_one le_rfl (by positivity)
    intro q hq
    exact (kinetic_bound (arg_nonneg hG (mul_pos hq.1 ht) k) (mul_pos hq.1 ht).le).trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht.le hq.2) (by norm_num))

def thirdTerm (G D : KineticMatrix) (t b : ℝ) (k : Grid 4) :=
  gauss G (radiusTime t) (1/2) k * scaled (Quadrature.raw G D b k) (radiusTime t)

theorem third_change (hG : matrixCube G (1/8)) (hd : 0 ≤ d)
    (h : ∀ i j, |D i j-E i j| ≤ d) (hm : |a-b| ≤ d) (k : Grid 4) (t : ℝ) :
    |thirdTerm G D t a k - thirdTerm G E t b k| ≤ 1000*d := by
  let T := radiusTime t
  let X := arg G T k
  let W := gauss G T (1/2) k
  have hx : 0 ≤ X := arg_nonneg hG (Mass.pos t) _
  have hw : 0 < W := Real.exp_pos _
  have h₁ : W ≤ 1 := Real.exp_le_one_iff.mpr (by change -(1/2)*X ≤ 0; linarith only [hx])
  have h₂ : W*X ≤ 2 := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (X/2)) hw.le
    have he : W*Real.exp (X/2) = 1 := by
      change Real.exp (-(1/2)*X)*_ = _
      rw [← Real.exp_add,show -(1/2)*X+X/2=0 by ring,Real.exp_zero]
    linarith only [hh,he,hw]
  rw [thirdTerm,thirdTerm,← mul_sub]
  rw [scaled_raw,scaled_raw]
  change |W * (_ - _)| ≤ _
  rw [show (scaled (baseRaw G k) T + a*scaled (mainRaw G k) T + axisValue D k*scaled (kineticRaw G k) T) -
      (scaled (baseRaw G k) T + b*scaled (mainRaw G k) T + axisValue E k*scaled (kineticRaw G k) T) =
      (a-b)*scaled (mainRaw G k) T + (axisValue D k-axisValue E k)*scaled (kineticRaw G k) T by ring]
  obtain ⟨hl,hu⟩ := scaled_bounds hG (Mass.pos t) k
  have hm' := mul_le_mul hm hl (abs_nonneg _) hd
  have he := mul_le_mul (axis_change hG hd h k) hu (abs_nonneg _)
    (mul_nonneg (by positivity) (show 0 ≤ axisValue G k from form_nonneg hG _))
  rw [abs_mul,abs_of_pos hw]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hw.le).trans ?_
  rw [abs_mul,abs_mul]
  have hb : 8*d*axisValue G k*(32*T) = 256*d*X := by unfold X arg axisValue; ring
  change _ ≤ 8*d*axisValue G k*(32*T) at he
  rw [hb] at he
  change _ ≤ d*(400+30*X) at hm'
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hm' he) hw.le,
    mul_le_mul_of_nonneg_left h₁ hd,mul_le_mul_of_nonneg_left h₂ hd,hd]

end Critical.TwoLoop.Physical.Character
