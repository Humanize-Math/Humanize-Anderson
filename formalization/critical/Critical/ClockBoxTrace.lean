import Critical.ClockBoxTable

/-! The two observed orders of the connected four-slot contraction. -/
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


theorem joined_three_sum (h : Inputs V D a x) (hs : Stationary μ V x)
    (p u w : Frequencies) :
    HasSum (fun l => multiplier a x l * (c₄ μ V (p.1,l) (l,p.2) u w).re)
      (joined₃ μ V a x p u w).re := by
  obtain ⟨_,hu⟩ := bounded h μ u
  obtain ⟨_,hw⟩ := bounded h μ w
  let f := fun q => c₃ μ V q u w
  have hh := ((((velocity_cov h μ p (hu.product hw)).sub (single_left h hs p f)).sub
    (single_right h hs p f)).sub (single_cross h hs p u w)).sub (single_cross h hs p w u)
  have he : HasSum (fun l => (multiplier a x l:ℂ)*c₄ μ V (p.1,l) (l,p.2) u w)
      (Force.covariance μ (sample D p) (centered μ V u*centered μ V w) -
        crossed μ V a x p w u - crossed μ V a x p u w -
          (diagonalRate μ V a x p:ℂ)*c₃ μ V p u w) := by
    convert hh using 1
    · funext l
      change _ = (multiplier a x l:ℂ)*Force.covariance μ (link V p l)
        (centered μ V u*centered μ V w) - _ - _ - _ - _
      rw [link,split₃ h]
      unfold f
      ring
    · simp only [diagonalRate,Complex.ofReal_add,Complex.ofReal_mul,f,Pi.mul_def]
      ring
  simpa only [joined₃,Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    using he.summable.hasSum.mapL Complex.reCLM

namespace FourPoint
open Quadrature

def packet (μ : Measure Z) (V : Z → UnitTorusOperator) (k l : Grid 4) :=
  (c₄ μ V (0,l) (l,0) (k,0) (0,k)).re + 2*(c₄ μ V (k,l) (l,0) (0,k) (0,0)).re

def reading (μ : Measure Z) (V : Z → UnitTorusOperator) (x p : ℝ) (k l : Grid 4) :=
  Real.exp (-radiusTime x)*packet μ V k l / ((radiusTime x)^2*p^3)

variable {G : KineticMatrix}

theorem visible {p : ℝ} (h : Inputs V D a x) (hs : Stationary μ V x)
    (ha : a.ω = matrixSymbol G) (hg : 0 < Real.sqrt G.det) (hp : 0 < p) (k : Grid 4) :
    Triple.testSum G (radiusTime x) (p/Real.sqrt G.det) (reading μ V x p k)
      (2*(thirdJoined μ V a x k/(radiusTime x*p^2))) := by
  have hh := (((joined_three_sum h hs (0,0) (k,0) (0,k)).add
    ((joined_three_sum h hs (k,0) (0,k) (0,0)).mul_left 2)).div_const (radiusTime x*p^2)).mul_left 2
  unfold Triple.testSum
  convert hh using 1
  funext l
  have hv : multiplier a x l = 2*radiusTime x*Real.exp (-radiusTime x)*gauss G (radiusTime x) 1 l := by
    rw [Mass.multiplier,ha,freeHeatSymbol,gauss,mul_assoc (2*_),← Real.exp_add]
    change 2*radiusTime x * Real.exp (-radiusTime x*(1+matrixForm G (periodicFrequency 1 l))) = _
    unfold arg
    congr 2
    ring
  rw [hv,reading,packet,wt]
  have ht := Mass.pos x
  field_simp
  ring

end FourPoint
end Critical.TwoLoop.Physical.Character
