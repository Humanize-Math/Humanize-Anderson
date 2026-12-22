import PaperAlignment.PrefixThinKernel
import Critical.MeanConnector

/-! The reduced connector is translation invariant and even, with dimensionless integrated mass bounded uniformly in the radius. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance shortCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance shortCostProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 850000

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable (a : RealAxis.HeatSymbol) (x : ℝ)

theorem thinLink_shift (t u v : UnitTorus) :
    thinLink a x (t+u,t+v) = thinLink a x (u,v) := by
  let e := (MeasurableEquiv.addLeft t).prodCongr (MeasurableEquiv.addLeft t)
  have he : MeasurePreserving e Source.haar Source.haar :=
    (measurePreserving_add_left volume t).prod (measurePreserving_add_left volume t)
  change (∫ z, Source.integrand (spareFog x) (Gaussian.link a x) (t+u,t+v) z ∂Source.haar) =
    ∫ z, Source.integrand (spareFog x) (Gaussian.link a x) (u,v) z ∂Source.haar
  rw [← he.integral_comp']
  apply integral_congr_ae
  filter_upwards with z
  change Source.integrand _ _ _ (t+z.1,t+z.2) = _
  simp only [Source.integrand,shift_link,spareFog,ContinuousMap.coe_mk,torusHeatKernel,
    add_sub_add_left_eq_sub]

theorem thinLink_swap (u v : UnitTorus) : thinLink a x (u,v) = thinLink a x (v,u) := by
  change (∫ z, Source.integrand (spareFog x) (Gaussian.link a x) (u,v) z ∂Source.haar) =
    ∫ z, Source.integrand (spareFog x) (Gaussian.link a x) (v,u) z ∂Source.haar
  rw [← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Source.integrand,Prod.fst_swap,Prod.snd_swap]
  rw [spareFog_swap x u,spareFog_swap x _ v,show Gaussian.link a x z.swap = Gaussian.link a x z from swap_link a x z.2 z.1]
  ring

def joiner_σ (z : UnitTorus) : ℂ := thinLink a x (z,0)

theorem joiner_cont_σ : Continuous (joiner_σ a x) :=
  Complex.continuous_ofReal.comp ((thinLink a x).continuous.comp (continuous_id.prodMk continuous_const))

theorem joiner_diff_σ (u v : UnitTorus) : joiner_σ a x (u-v) = (thinLink a x (u,v):ℂ) := by
  unfold joiner_σ
  rw [← thinLink_shift a x v (u-v) 0,add_zero,add_sub_cancel]

theorem joiner_even_σ (u : UnitTorus) : joiner_σ a x (-u) = joiner_σ a x u := by
  rw [← zero_sub u,joiner_diff_σ,thinLink_swap]
  rfl

theorem joiner_bounds_σ :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      (s : ℝ), Real.exp s ≤ 1 → 2*Real.pi*Real.exp s ≤ 1 →
      let K := joiner_σ (matrixHeat G hG) s
      (∀ y, ‖K y‖ ≤ B*(Real.exp s)⁻¹^2) ∧
        uvWeightedL1 volume (uvScaledExteriorWeight (Real.exp s) 8)
          (fun z : Fin 1 → UnitTorus ↦ K (z 0)) ≤ B*(Real.exp s)^2 := by
  obtain ⟨D,c,hD,hc,h⟩ := thinLink_bound
  obtain ⟨C,hC,hW⟩ := exists_scaledCumulantNorm_meanRelativeKernel_le_of_exp hc
  refine ⟨D+C*D,by positivity,?_⟩
  intro G hG s hs hπ K
  let r := Real.exp s
  have hr : 0 < r := Real.exp_pos _
  have hb (y : UnitTorus) : ‖K y‖ ≤ D*r⁻¹^2*Real.exp (-(c*(dist y 0/r))) := by
    dsimp only [K,joiner_σ]
    rw [Complex.norm_real,Real.norm_eq_abs,← neg_mul]
    exact h hG s hs hπ y 0
  constructor
  · intro y
    refine (hb y).trans ((mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hh := hW hr (show 0 ≤ D*r^2 by positivity)
      (fun z => K z.2) ((joiner_cont_σ _ _).measurable.comp measurable_snd)
      (fun y => (hb y).trans_eq (by field_simp; ring))
    rw [scaledCumulantNorm,zpow_zero,one_mul] at hh
    exact hh.trans (by rw [← mul_assoc,add_mul]; exact le_add_of_nonneg_left (by positivity))

end Critical.Shield.Alarm.Mass.Force
