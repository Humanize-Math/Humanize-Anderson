import Critical.AlarmFluxMixThird

/-! Scale the centered mark to the ordinary dimensions before
evaluating the two bilinear terms. Subtracting a scalar identity
does not change the centered heat column. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Method Set Mass
open scoped ComplexConjugate ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {V U : Z → UnitTorusOperator}


def markResidual (μ : Measure Z) (U : Z → UnitTorusOperator) (x : ℝ) :=
  let m := ∫ z, Kernel.constant U z ∂μ
  (radiusTime x)⁻¹ • (fun z => U z - (m:ℂ) • (1:UnitTorusOperator))

theorem SymField.identity_field (Z : Type) [MeasurableSpace Z] :
    SymField (fun _ : Z => (1:UnitTorusOperator)) :=
  ⟨measurable_const,⟨‖(1:UnitTorusOperator)‖,norm_nonneg _,fun _ => le_rfl⟩,fun _ _ _ => rfl⟩

theorem SymField.residual (h : SymField U) (μ : Measure Z) (x : ℝ) :
    SymField (markResidual μ U x) := by
  let m := ∫ z, Kernel.constant U z ∂μ
  have he : (fun z => U z - (m:ℂ) • (1:UnitTorusOperator)) =
      U + (-m) • (fun _ => (1:UnitTorusOperator)) := by
    funext z
    rw [Pi.add_apply,Pi.smul_apply,Complex.coe_smul,neg_smul,sub_eq_add_neg]
  unfold markResidual
  dsimp only
  exact SymField.smul (by rw [show (∫ z, Kernel.constant U z ∂μ) = m from rfl,he]
                          exact h.add ((SymField.identity_field Z).smul _)) _

theorem erase_center (μ : Measure Z) [IsProbabilityMeasure μ] (h : SymField U)
    (b : ℝ) (z : Z) :
    centeredColumn μ (fun z => U z - (b:ℂ) • (1:UnitTorusOperator)) z =
      centeredColumn μ U z := by
  have he (u) : Kernel.constant (fun z => U z - (b:ℂ) • (1:UnitTorusOperator)) u =
      Kernel.constant U u - b := by
    simp only [Kernel.constant,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,inner_sub_right,inner_smul_right,
      inner_self_eq_norm_sq_to_K,
      show ‖unitVector‖ = 1 from (torusOperatorMode_orthonormal 1).norm_eq_one _,
      RCLike.ofReal_one,one_pow,mul_one,Complex.sub_re,Complex.ofReal_re]
  simp only [centeredColumn,he,integral_sub (h.constant μ) (integrable_const b),
    integral_const,measureReal_univ_eq_one,one_smul,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,Complex.ofReal_sub,sub_smul]
  abel

theorem scaled_cubic (μ : Measure Z) [IsProbabilityMeasure μ]
    (V : Z → UnitTorusOperator) (g : SymField U) (a : RealAxis.HeatSymbol) (x : ℝ) :
    let T := markResidual μ U x
    let D := fun z => V z * connector a x * V z
    mixedCubic μ V U a x = radiusTime x •
      (pairSource μ T D x + pairSource μ V (twoLegs V T a x) x) := by
  intro T D
  let m := ∫ z, Kernel.constant U z ∂μ
  let U' := fun z => U z - (m:ℂ) • (1:UnitTorusOperator)
  have he : pairSource μ U D x = pairSource μ U' D x := by
    apply integral_congr_ae
    filter_upwards with z
    have hh : smoothColumn μ U' x z = smoothColumn μ U x z := by
      change torusFourierHeat _ _ (centeredColumn μ U' z) = _
      rw [erase_center μ g]
      rfl
    rw [crossed,crossed,hh]
  have hs : twoLegs V T a x = (radiusTime x)⁻¹ • twoLegs V U' a x := by
    funext z
    change ((radiusTime x)⁻¹ • U' z) * connector a x * V z +
      V z * connector a x * ((radiusTime x)⁻¹ • U' z) = _
    simp only [twoLegs,smul_mul_assoc,mul_smul_comm,Pi.smul_apply,smul_add]
  rw [hs,pair_sym μ T,show T = (radiusTime x)⁻¹ • U' from rfl,
    pair_smul,pair_smul,pair_sym μ D,← smul_add,smul_inv_smul₀ (Mass.pos x).ne',← he]
  rfl

end Critical.Shield.Alarm.OffBall.Source.Mark
