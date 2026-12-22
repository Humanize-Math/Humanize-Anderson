import Critical.ClockCutSum

/-! Each cross term is supported at exactly one conserved momentum. -/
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


def c₅ (μ : Measure Z) (V : Z → UnitTorusOperator) (p q u w y : Frequencies) :=
  uvOrderedCumulant μ ![sample V p,sample V q,sample V u,sample V w,sample V y]

def active (μ : Measure Z) (V D : Z → UnitTorusOperator) (p u w y : Frequencies) :=
  uvOrderedCumulant μ ![sample D p,sample V u,sample V w,sample V y]

def splitL (p u : Frequencies) := p.1 + u.1 - u.2
def splitR (p u : Frequencies) := p.2 + u.2 - u.1

def left (μ : Measure Z) (V : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x : ℝ)
    (p u w y : Frequencies) :=
  let l := splitL p u
  (multiplier a x l:ℂ) * (c₂ μ V (p.1,l) u * c₃ μ V (l,p.2) w y)

def right (μ : Measure Z) (V : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x : ℝ)
    (p u w y : Frequencies) :=
  let l := splitR p u
  (multiplier a x l:ℂ) * (c₂ μ V (l,p.2) u * c₃ μ V (p.1,l) w y)

def apart (μ : Measure Z) (V : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x : ℝ)
    (p u w y : Frequencies) :=
  left μ V a x p u w y + left μ V a x p w u y + left μ V a x p y u w +
  right μ V a x p u w y + right μ V a x p w u y + right μ V a x p y u w

variable (h : Inputs V D a x) (hs : Stationary μ V x)
include h hs

theorem single_L (p u w y : Frequencies) :
    HasSum (fun l => (multiplier a x l:ℂ) * (c₂ μ V (p.1,l) u*c₃ μ V (l,p.2) w y))
      (left μ V a x p u w y) := by
  apply hasSum_single (splitL p u)
  intro l hl
  have he : l-p.1+(u.2-u.1) ≠ 0 := by
    rw [show l-p.1+(u.2-u.1) = l-splitL p u by unfold splitL; abel]
    exact sub_ne_zero.mpr hl
  rw [second_vanish h hs (p.1,l) u he,zero_mul,mul_zero]

theorem single_R (p u w y : Frequencies) :
    HasSum (fun l => (multiplier a x l:ℂ) * (c₂ μ V (l,p.2) u*c₃ μ V (p.1,l) w y))
      (right μ V a x p u w y) := by
  apply hasSum_single (splitR p u)
  intro l hl
  have he : p.2-l+(u.2-u.1) ≠ 0 := by
    rw [show p.2-l+(u.2-u.1) = splitR p u-l by unfold splitR; abel]
    exact sub_ne_zero.mpr hl.symm
  rw [second_vanish h hs (l,p.2) u he,zero_mul,mul_zero]

theorem contraction (p u w y : Frequencies) :
    HasSum (fun l => (multiplier a x l:ℂ)*c₅ μ V (p.1,l) (l,p.2) u w y)
      (active μ V D p u w y - (diagonalRate μ V a x p:ℂ)*c₄ μ V p u w y - apart μ V a x p u w y) := by
  obtain ⟨_,hu⟩ := sample_bound h u
  obtain ⟨_,hw⟩ := sample_bound h w
  obtain ⟨_,hy⟩ := sample_bound h y
  let f := fun q => c₄ μ V q u w y
  have hh := (((((single_L h hs p u w y).add (single_L h hs p w u y)).add
    (single_L h hs p y u w)).add (single_R h hs p u w y)).add (single_R h hs p w u y)).add
      (single_R h hs p y u w)
  have he := ((HasSum.sub (series_four (p:=p) h μ hu hw hy) (single_left h hs p f)).sub
    (single_right h hs p f)).sub hh
  convert he using 1
  · funext l
    have hc := split_quartet μ (sample_bound h (p.1,l)).choose_spec
      (sample_bound h (l,p.2)).choose_spec hu hw hy
    simp only [link,hc,f,average,c₂,c₃,c₄,c₅]
    ring
  · simp only [apart,diagonalRate,Complex.ofReal_add,Complex.ofReal_mul,f,active]
    ring

end FourPoint
end Critical.TwoLoop.Physical.Character

