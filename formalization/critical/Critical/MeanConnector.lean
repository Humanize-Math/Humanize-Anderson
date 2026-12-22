import Critical.AlarmScaleConnector
import Critical.AlarmForceStationary
import FixedMass.PhysicalMarkedMeanUniform

/-! Symmetry and weighted mass of the residual connector after
taking one sixteenth of heat time on each endpoint. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 670000


variable (a : RealAxis.HeatSymbol) (x : ℝ)

theorem shift_residual (z : UnitTorus) (u : UnitTorusL2) :
    residual a x (torusTranslationIsometry z u) =
      torusTranslationIsometry z (residual a x u) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [residual,torusFourierMultiplier_repr,Stay.repr_shift,Stay.repr_shift,
    torusFourierMultiplier_repr,mul_assoc]

theorem residual_symm (u v : UnitTorusL2) :
    ⟪residual a x u,v⟫_ℂ = ⟪u,residual a x v⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map (residual a x u),← e.inner_map_map u,lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e (residual a x u) k,e v k⟫_ℂ = ⟪e u k,e (residual a x v) k⟫_ℂ
  simp only [e,residual,torusFourierMultiplier_repr,← smul_eq_mul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal]

theorem shift_link (t u v : UnitTorus) :
    Gaussian.link a x (t+u,t+v) = Gaussian.link a x (u,v) := by
  simp only [Gaussian.link,ContinuousMap.coe_mk,kernel,physicalHeatSmoothedKernel,
    ← physicalHeatVector_translate,shift_residual,(torusTranslationIsometry t).inner_map_map]

theorem swap_link (u v : UnitTorus) :
    Gaussian.link a x (u,v) = Gaussian.link a x (v,u) := by
  simp only [Gaussian.link,ContinuousMap.coe_mk,kernel,physicalHeatSmoothedKernel]
  rw [← residual_symm,← inner_conj_symm,Complex.conj_re]

theorem peeled_shift (t u v : UnitTorus) :
    peeled a x (t+u,t+v) = peeled a x (u,v) := by
  let e := (MeasurableEquiv.addLeft t).prodCongr (MeasurableEquiv.addLeft t)
  have he : MeasurePreserving e Source.haar Source.haar :=
    (measurePreserving_add_left volume t).prod (measurePreserving_add_left volume t)
  change (∫ z, Source.integrand (fog x) (Gaussian.link a x) (t+u,t+v) z ∂Source.haar) =
    ∫ z, Source.integrand (fog x) (Gaussian.link a x) (u,v) z ∂Source.haar
  rw [← he.integral_comp']
  apply integral_congr_ae
  filter_upwards with z
  change Source.integrand _ _ _ (t+z.1,t+z.2) = _
  simp only [Source.integrand,shift_link,fog,ContinuousMap.coe_mk,torusHeatKernel,
    add_sub_add_left_eq_sub]

theorem peeled_swap (u v : UnitTorus) : peeled a x (u,v) = peeled a x (v,u) := by
  change (∫ z, Source.integrand (fog x) (Gaussian.link a x) (u,v) z ∂Source.haar) =
    ∫ z, Source.integrand (fog x) (Gaussian.link a x) (v,u) z ∂Source.haar
  rw [← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Source.integrand,Prod.fst_swap,Prod.snd_swap]
  rw [fog_swap x u,fog_swap x _ v,show Gaussian.link a x z.swap = Gaussian.link a x z from swap_link a x z.2 z.1]
  ring

def joiner (z : UnitTorus) : ℂ := peeled a x (z,0)

theorem joiner_cont : Continuous (joiner a x) :=
  Complex.continuous_ofReal.comp ((peeled a x).continuous.comp (continuous_id.prodMk continuous_const))

theorem joiner_diff (u v : UnitTorus) : joiner a x (u-v) = (peeled a x (u,v):ℂ) := by
  unfold joiner
  rw [← peeled_shift a x v (u-v) 0,add_zero,add_sub_cancel]

theorem joiner_even (u : UnitTorus) : joiner a x (-u) = joiner a x u := by
  rw [← zero_sub u,joiner_diff,peeled_swap]
  rfl

theorem joiner_bounds :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      (s : ℝ), Real.exp s ≤ 1 → 2*Real.pi*Real.exp s ≤ 1 →
      let K := joiner (matrixHeat G hG) s
      (∀ y, ‖K y‖ ≤ B*(Real.exp s)⁻¹^2) ∧
        uvWeightedL1 volume (uvScaledExteriorWeight (Real.exp s) 8)
          (fun z : Fin 1 → UnitTorus ↦ K (z 0)) ≤ B*(Real.exp s)^2 := by
  obtain ⟨D,c,hD,hc,h⟩ := peeled_bound
  obtain ⟨C,hC,hW⟩ := exists_scaledCumulantNorm_meanRelativeKernel_le_of_exp hc
  refine ⟨D+C*D,by positivity,?_⟩
  intro G hG s hs hπ K
  let r := Real.exp s
  have hr : 0 < r := Real.exp_pos _
  have hb (y : UnitTorus) : ‖K y‖ ≤ D*r⁻¹^2*Real.exp (-(c*(dist y 0/r))) := by
    dsimp only [K,joiner]
    rw [Complex.norm_real,Real.norm_eq_abs,← neg_mul]
    exact h hG s hs hπ y 0
  constructor
  · intro y
    refine (hb y).trans ((mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hh := hW hr (show 0 ≤ D*r^2 by positivity)
      (fun z => K z.2) ((joiner_cont _ _).measurable.comp measurable_snd)
      (fun y => (hb y).trans_eq (by field_simp; ring))
    rw [scaledCumulantNorm,zpow_zero,one_mul] at hh
    exact hh.trans (by rw [← mul_assoc,add_mul]; exact le_add_of_nonneg_left (by positivity))

end Critical.Shield.Alarm.Mass.Force
