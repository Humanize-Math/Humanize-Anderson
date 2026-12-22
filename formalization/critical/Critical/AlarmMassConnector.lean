import Critical.AlarmMassGreen
import Critical.AlarmMassSlots
import Critical.AlarmDiagonal

/-! The centered cubic uses the actual constant projection of the two
outer slots. The mean is put back using the constant Fourier eigenvalue
of the logarithmic heat connector. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass
open scoped FixedMass InnerProductSpace

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

abbrev unitVector : UnitTorusL2 := torusOperatorMode 1 0

def factor (a : RealAxis.HeatSymbol) (x : ℝ) :=
  2*radiusTime x * freeHeatSymbol (radiusTime x) (a.ω 0)

theorem row (a : RealAxis.HeatSymbol) (x : ℝ) (u : UnitTorusL2) :
    ⟪unitVector, connector a x u⟫_ℂ = (factor a x : ℂ)*⟪unitVector,u⟫_ℂ := by
  have hh := heat_repr a (pos x) u 0
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    torusOperatorFourierBasis_apply] at hh
  unfold unitVector
  rw [connector,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,
    hh,factor,Complex.ofReal_mul (2*radiusTime x),← mul_assoc]

theorem column (a : RealAxis.HeatSymbol) (x : ℝ) :
    connector a x unitVector = (factor a x : ℂ) • unitVector := by
  rw [connector,ContinuousLinearMap.smul_apply,← Complex.coe_smul,factor,Complex.ofReal_mul (2*radiusTime x),
    ← smul_smul]
  congr 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext l
  rw [heat_repr a (pos x),map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hl : l = 0
  · rw [hl]
  · rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,unitVector,
      (torusOperatorMode_orthonormal 1).inner_eq_zero hl,mul_zero,mul_zero]

def centeredEnergy (a : RealAxis.HeatSymbol) (x m : ℝ) (V : UnitTorusOperator) :=
  let v := V unitVector - (m:ℂ) • unitVector
  (⟪v,connector a x v⟫_ℂ).re

theorem centeredEnergy_eq (a : RealAxis.HeatSymbol) (x m : ℝ) (V : UnitTorusOperator)
    (hs : ∀ u v, ⟪V u,v⟫_ℂ = ⟪u,V v⟫_ℂ) :
    centeredEnergy a x m V =
      (⟪unitVector,(V*connector a x*V) unitVector⟫_ℂ).re -
        2*factor a x*m*(⟪unitVector,V unitVector⟫_ℂ).re + factor a x*m^2 := by
  have he : ⟪unitVector,unitVector⟫_ℂ = 1 := by
    simpa [unitVector] using orthonormal_iff_ite.mp (torusOperatorMode_orthonormal 1)
      (0 : Grid 4) 0
  simp only [centeredEnergy,map_sub,map_smul,column,inner_sub_left,inner_sub_right,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,he,row,ContinuousLinearMap.mul_apply,
    hs,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,
    Complex.one_im]
  ring

variable {Z : Type} [MeasurableSpace Z]

def triple (μ : Measure Z) (V : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x : ℝ) :=
  let m := ∫ z, Kernel.constant V z ∂μ
  ∫ z, (Kernel.constant V z - m) * centeredEnergy a x m (V z) ∂μ

theorem triple_eq (μ : Measure Z) (V : Z → UnitTorusOperator)
    (a : RealAxis.HeatSymbol) (x : ℝ)
    (hs : ∀ z u v, ⟪V z u,v⟫_ℂ = ⟪u,V z v⟫_ℂ) :
    triple μ V a x = connected μ (Kernel.constant V)
      (Kernel.constant (fun z => V z * connector a x * V z)) (factor a x) := by
  apply integral_congr_ae
  filter_upwards with z
  exact congrArg (fun y => (Kernel.constant V z - ∫ w, Kernel.constant V w ∂μ) * y)
    (centeredEnergy_eq a x _ _ (hs z))

end Critical.Shield.Alarm.Mass
