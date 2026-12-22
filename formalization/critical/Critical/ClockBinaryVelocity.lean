import Critical.ClockBinaryAngle

/-! A second-order slot with diagonal momentum at one vertex and zero momentum at the other. -/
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




namespace Diagonal


def realSlot (μ : Measure Z) (V : Z → UnitTorusOperator) (k : Grid 4) (z : Z) :=
  (Mass.coeff (V z (torusOperatorMode 1 k) - (Projection.mode μ V k:ℂ) • torusOperatorMode 1 k) k).re

def three (μ : Measure Z) (V : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x : ℝ)
    (k : Grid 4) :=
  (joined₂ μ V a x (k,k) (0,0)).re + (joined₂ μ V a x (0,0) (k,k)).re

variable (h : Inputs V D a x) (hs : Stationary μ V x)
include h

theorem real_center (μ : Measure Z) [IsProbabilityMeasure μ] (k : Grid 4) (z : Z) :
    (centered μ V (k,k) z).im = 0 := by
  have he : centered μ V (k,k) z = conj (centered μ V (k,k) z) := reverse h μ (k,k) z
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi
  linarith only [hi]

include hs

theorem value (k : Grid 4) : mixedPair μ V k = ∫ z, realSlot μ V k z*realSlot μ V 0 z ∂μ := by
  obtain ⟨_,hk⟩ := bounded h μ (k,k)
  obtain ⟨_,hl⟩ := bounded h μ (0,0)
  rw [mixedPair,second_center h,← real_total _ (hk.product hl).integrable]
  apply integral_congr_ae
  filter_upwards with z
  rw [Complex.mul_re,real_center h μ,zero_mul,sub_zero,actual h hs,actual h hs]
  rfl

theorem entry (k l : Grid 4) :
    Integrable (fun z => realSlot μ D k z * realSlot μ V l z) μ ∧
    (∫ z, realSlot μ D k z * realSlot μ V l z ∂μ) =
      (joined₂ μ V a x (k,k) (l,l)).re + diagonalRate μ V a x (k,k)*(c₂ μ V (k,k) (l,l)).re := by
  obtain ⟨_,hD⟩ := velocity_center h μ (k,k)
  obtain ⟨_,hV⟩ := bounded h μ (l,l)
  have he (z) : realSlot μ D k z * realSlot μ V l z =
      (centered μ D (k,k) z * centered μ V (l,l) z).re := by
    rw [Complex.mul_re,real_center h μ,mul_zero,sub_zero,actual h hs,velocity_actual h hs]
    rfl
  simp only [he]
  refine ⟨(hD.product hV).integrable.re,?_⟩
  rw [real_total _ (hD.product hV).integrable,← velocity_product h μ (k,k) hV,
    contraction₂ h hs,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero]

theorem velocity (k : Grid 4) :
    (∫ z, realSlot μ D k z * realSlot μ V 0 z + realSlot μ V k z * realSlot μ D 0 z ∂μ) =
      three μ V a x k +
      2*(multiplier a x k*Projection.mode μ V k+multiplier a x 0*Projection.mode μ V 0)*mixedPair μ V k := by
  obtain ⟨hi,h₁⟩ := entry h hs k 0
  obtain ⟨hj,h₂⟩ := entry h hs 0 k
  have he : c₂ μ V (0,0) (k,k) = c₂ μ V (k,k) (0,0) := by
    rw [second_center h,second_center h]
    exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)
  simp_rw [mul_comm (realSlot μ V k _) (realSlot μ D 0 _)]
  rw [integral_add hi hj,h₁,h₂,he]
  simp only [diagonalRate,three,mixedPair]
  ring

end Diagonal
end Critical.TwoLoop.Physical.Character
