import Critical.ClockWickThird

/-! The two binary contractions using reality and conservation of momentum. -/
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




def mixedPair (μ : Measure Z) (V : Z → UnitTorusOperator) (k : Grid 4) :=
  (c₂ μ V (k,k) (0,0)).re

def binary (μ : Measure Z) (V : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x : ℝ)
    (k : Grid 4) :=
  (multiplier a x k + multiplier a x (-k)) * covariance μ V 0 k ^ 2 +
  2*multiplier a x 0 * covariance μ V 0 k * covariance μ V 0 0 +
  2*multiplier a x k * mixedPair μ V k * covariance μ V 0 k

variable (h : Inputs V D a x) (hs : Stationary μ V x)
include h hs

theorem reflected (hr : Force.Mean.Preserves V) (k : Grid 4) (z : Z) :
    centered μ V (-k,0) z = centered μ V (0,k) z ∧
    centered μ V (0,-k) z = centered μ V (k,0) z := by
  let f := V z unitVector - (Projection.mode μ V 0:ℂ) • unitVector
  have hu : unitTorusL2Conjugation unitVector = unitVector := by
    change unitTorusL2Conjugation (torusOperatorMode 1 0) = torusOperatorMode 1 0
    rw [unitTorusL2Conjugation_mode,neg_zero]
  have hi : unitTorusL2Conjugation f = f := by
    unfold f
    simp only [map_sub,unitTorusL2Conjugation_smul,hr z,hu,Complex.conj_ofReal]
  have he := inner_unitTorusL2Conjugation (torusOperatorMode 1 k) f
  rw [unitTorusL2Conjugation_mode,hi] at he
  have hz : centered μ V (-k,0) z = conj (centered μ V (k,0) z) := by
    rw [actual h hs,actual h hs]
    exact he
  have ht (l : Grid 4) : centered μ V (0,l) z = conj (centered μ V (l,0) z) :=
    reverse h μ (l,0) z
  rw [ht,ht,hz,starRingEnd_self_apply]
  exact ⟨rfl,rfl⟩

theorem binary_eq (hr : Force.Mean.Preserves V) (k : Grid 4) :
    thirdCrossed μ V a x k = binary μ V a x k := by
  have h₀ := pair_moment h hs 0 k
  have h₁ : c₂ μ V (0,k) (k,0) = (covariance μ V 0 k : ℂ) := by
    rw [← h₀,second_center h,second_center h]
    exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)
  have h₂ : c₂ μ V (0,-k) (0,k) = (covariance μ V 0 k : ℂ) := by
    rw [← h₀,second_center h,second_center h]
    exact integral_congr_ae (.of_forall fun z => by dsimp only; rw [(reflected h hs hr k z).2])
  have h₃ : c₂ μ V (-k,0) (k,0) = (covariance μ V 0 k : ℂ) := by
    rw [← h₁,second_center h,second_center h]
    exact integral_congr_ae (.of_forall fun z => by dsimp only; rw [(reflected h hs hr k z).1])
  simp only [thirdCrossed,crossed,zero_add,sub_zero,add_zero,zero_sub,sub_self,
    h₀,h₁,h₂,h₃,pair_moment h hs 0 0,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    binary,mixedPair]
  ring

end Critical.TwoLoop.Physical.Character
