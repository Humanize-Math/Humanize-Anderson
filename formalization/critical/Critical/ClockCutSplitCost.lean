import Critical.ClockCutThree

/-! Cost of splitting a marked leg into one covariance and one third cumulant. -/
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

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}





namespace FourPoint
open Quadrature


variable {G : KineticMatrix}


open Shield.Alarm.Mass.Force.Mean PairPath

open Triple Twist
variable {z : Record.Box} {t : ℝ}


theorem half_gauss (G : KineticMatrix) (t : ℝ) (i : Grid 4) :
    gauss G t 1 i = gauss G t (1/2) i * gauss G t (1/2) i := by
  rw [gauss,gauss,← Real.exp_add]
  congr 1
  ring

theorem half_le (hG : matrixCube G (1/8)) (ht : 0 < t) (i : Grid 4) :
    gauss G t (1/2) i ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (arg_nonneg hG ht _))

theorem shade_join (G : KineticMatrix) (x : ℝ) (m k l : Grid 4) :
    shade G x (m,l) * shade G x (l,k) =
      gauss G (radiusTime x) (1/2) l * shade G x (m,k) := by
  unfold shade gauss
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem shade_same (G : KineticMatrix) (x : ℝ) (k : Grid 4) :
    shade G x (k,k) = gauss G (radiusTime x) (1/2) k := by
  rw [shade,gauss,gauss,← Real.exp_add]
  congr 1
  ring

theorem multiplier_eq (ha : a.ω = matrixSymbol G) (x : ℝ) (l : Grid 4) :
    Mass.multiplier a x l = 2*radiusTime x * Real.exp (-(radiusTime x)) * gauss G (radiusTime x) 1 l := by
  rw [Mass.multiplier,ha,freeHeatSymbol,mul_assoc (2*radiusTime x),gauss,← Real.exp_add]
  unfold matrixSymbol arg
  congr 2
  ring

theorem split_cost {t a h b w u v Y E F H : ℝ} {C D : ℂ}
    (ht : 0 < t) (ha : 0 < a) (ha' : a ≤ 1) (hh : 0 < h) (hh' : h ≤ 1)
    (hw : 0 ≤ w) (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (he : h*w = u*v)
    (hC : u*‖C-(b:ℂ)‖ ≤ E) (hD : v*‖D‖ ≤ F) (hr : v*|a*D.re-t*b^2*Y| ≤ H) :
    w * |(((2*t*a*(h*h):ℝ):ℂ) * (C*D)).re - 2*t^2*b^3*(h*h*Y)| ≤
      2*t*(E*F+|b| *H) := by
  have heq : (((2*t*a*(h*h):ℝ):ℂ) * (C*D)).re - 2*t^2*b^3*(h*h*Y) =
      2*t*(h*h) * (a*((C-(b:ℂ))*D).re + b*(a*D.re-t*b^2*Y)) := by
    simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  have hp := mul_nonneg hu (norm_nonneg (C-(b:ℂ)))
  have he' : w*(h*h) ≤ u*v := by
    rw [← he,mul_comm w,mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hh'
  rw [heq,abs_mul,abs_of_nonneg (show 0 ≤ 2*t*(h*h) by positivity),
    show ∀ u : ℝ, w * (2*t*(h*h)*u) = 2*t*(w*(h*h)*u) by intro;ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_mul he' (abs_add_le _ _) (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_add,abs_mul,abs_of_pos ha,abs_mul]
  apply add_le_add
  · have hc : a*|((C-(b:ℂ))*D).re| ≤ ‖C-(b:ℂ)‖*‖D‖ := by
      rw [← norm_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha').trans (Complex.abs_re_le_norm _)
    apply (mul_le_mul_of_nonneg_left hc (mul_nonneg hu hv)).trans
    rw [mul_mul_mul_comm]
    exact mul_le_mul hC hD (by positivity) (hp.trans hC)
  · rw [show ∀ x : ℝ, u*v*(|b| *x) = |b| *(u*(v*x)) by intro;ring]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (by positivity) hu').trans hr)
      (abs_nonneg _)

end FourPoint
end Critical.TwoLoop.Physical.Character

