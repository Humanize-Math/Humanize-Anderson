import Critical.ClockTwistTree

/-! The real part of each joined two-slot derivative is a genuine weighted series. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 190000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}





open Quadrature

theorem joined_two_sum (h : Inputs V D a x) (hs : Stationary μ V x)
    (p u : Frequencies) :
    HasSum (fun l => multiplier a x l * (c₃ μ V (p.1,l) (l,p.2) u).re)
      (joined₂ μ V a x p u).re := by
  obtain ⟨_,hu⟩ := bounded h μ u
  let f := fun q => c₂ μ V q u
  have hh := ((velocity_cov h μ p hu).sub (single_left h hs p f)).sub (single_right h hs p f)
  have he : HasSum (fun l => (multiplier a x l:ℂ)*c₃ μ V (p.1,l) (l,p.2) u)
      (Force.covariance μ (sample D p) (centered μ V u) -
        (diagonalRate μ V a x p:ℂ)*c₂ μ V p u) := by
    convert hh using 1
    · funext l
      rw [link,split₂ h]
      unfold f
      ring
    · simp only [diagonalRate,Complex.ofReal_add,Complex.ofReal_mul,f]
      ring
  simpa only [joined₂,Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    using he.summable.hasSum.mapL Complex.reCLM

namespace Triple

def observe (μ : Measure Z) (V : Z → UnitTorusOperator) (x p : ℝ)
    (u w : Frequencies) (l : Grid 4) :=
  Real.exp (-radiusTime x)*(c₃ μ V (u.1,l) (l,u.2) w).re / (radiusTime x*p^2)

def testSum (G : KineticMatrix) (t b : ℝ) (F : Grid 4 → ℝ) (X : ℝ) :=
  HasSum (fun l => 4*b*wt G t*(gauss G t 1 l*F l)) X

variable {G : KineticMatrix} {F H : Grid 4 → ℝ} {t b A B : ℝ}

theorem testSum.sub (h : testSum G t b F A) (q : testSum G t b H B) :
    testSum G t b (fun l => F l-H l) (A-B) := by
  unfold testSum
  convert HasSum.sub h q using 1
  funext l
  ring

theorem testSum.average (h : testSum G t b F A) (q : testSum G t b H B) :
    testSum G t b (fun l => (F l+H l)/2) ((A+B)/2) := by
  unfold testSum
  convert (HasSum.add h q).div_const 2 using 1
  funext l
  ring

theorem testSum.reflect (h : testSum G t b F A) :
    testSum G t b (Twist.sym F) A := by
  have hh : testSum G t b (fun l => F (-l)) A := by
    have hu := (Equiv.neg (Grid 4)).hasSum_iff.mpr (show HasSum _ _ from h)
    unfold testSum
    convert hu using 1
    funext l
    simp [gauss,arg_neg]
  simpa only [show (A+A)/2 = A by ring] using h.average hh

theorem observed_sum {p : ℝ} (h : Inputs V D a x) (hs : Stationary μ V x)
    (ha : a.ω = matrixSymbol G) (hg : 0 < Real.sqrt G.det) (hp : 0 < p) (u w : Frequencies) :
    testSum G (radiusTime x) (p/Real.sqrt G.det) (observe μ V x p u w)
      (2*(joined₂ μ V a x u w).re/p) := by
  have hh := ((joined_two_sum h hs u w).mul_left 2).div_const p
  unfold testSum
  convert hh using 1
  funext l
  have hv : multiplier a x l = 2*radiusTime x*Real.exp (-radiusTime x)*gauss G (radiusTime x) 1 l := by
    rw [Mass.multiplier,ha,freeHeatSymbol,gauss,mul_assoc (2*_),← Real.exp_add]
    change 2*radiusTime x * Real.exp (-radiusTime x*(1+matrixForm G (periodicFrequency 1 l))) = _
    unfold arg
    congr 2
    ring
  rw [hv,observe,wt]
  have ht := Mass.pos x
  field_simp
  ring

end Triple
end Critical.TwoLoop.Physical.Character
