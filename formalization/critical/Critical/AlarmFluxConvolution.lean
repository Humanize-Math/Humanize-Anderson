import Critical.AlarmFluxTranslation
import Critical.AlarmColumnProfile
import Critical.ContactSurveyAverage
import FixedMass.PhysicalHeatCumulantMass

/-! A stationary marked mean on a real test. Use relative coordinates
before applying the quadratic translation estimate. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400

open scoped ComplexConjugate
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

local notation "ν" => (volume : Measure UnitTorus)
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))

open Trajectory.FirstContact.Contact.HeatBudget

theorem real_profile (f : UnitTorusL2) (F : C(UnitTorus,ℝ))
    (hf : ∀ᵐ x ∂ν, f x = (F x:ℂ)) (x : UnitTorus) :
    (⟪torusTranslationIsometry x f,f⟫_ℂ).re = ∫ y, F y * F (y+x) := by
  change (profileC f x).re = _
  rw [profileC_eq f (F := fun u => (F u:ℂ)) hf,← integral_add_right_eq_self
    (fun y => (F y:ℂ)*conj (F (y-x):ℂ)) x]
  simp only [add_sub_cancel_right,Complex.conj_ofReal,← Complex.ofReal_mul,
    integral_complex_ofReal,Complex.ofReal_re]
  exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)

theorem real_convolution (F : C(UnitTorus,ℝ)) (V : UnitTorus × UnitTorus → ℝ)
    (hc : Continuous V) (hs : ∀ a x y, V (x+a,y+a) = V (x,y))
    (f : UnitTorusL2) (hf : ∀ᵐ x ∂ν, f x = (F x:ℂ)) :
    (∫ z, (F z.1 * F z.2) * V z ∂ρ) =
      ∫ y, (⟪torusTranslationIsometry y f,f⟫_ℂ).re * V (0,y) := by
  let G (p : UnitTorus × UnitTorus) := F p.1 * F p.2 * V p
  let H (p : UnitTorus × UnitTorus) := F p.1 * F (p.1+p.2) * V (0,p.2)
  have hg : Integrable G ρ := (show Continuous G by unfold G; fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hh : Integrable H ρ := (show Continuous H by unfold H; fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hr (x : UnitTorus) : (∫ y, G (x,y)) = ∫ y, H (x,y) := by
    rw [← integral_add_left_eq_self (fun y => G (x,y)) x]
    exact integral_congr_ae (.of_forall fun y => by
      dsimp only [G,H]
      rw [show V (x,x+y) = V (0,y) by simpa only [zero_add,add_comm y x] using hs x 0 y])
  rw [integral_prod G hg]
  simp_rw [hr]
  rw [← integral_prod H hh,integral_prod_symm H hh]
  exact integral_congr_ae (.of_forall fun y => by
    dsimp only [H]
    rw [real_profile f F hf,← integral_mul_const])

theorem mean_error {t : ℝ} (ht : 0 < t) (U : UnitTorusOperator)
    (hs : ∀ a x y, (physicalHeatSmoothedKernel ht U (x+a,y+a)).re =
      (physicalHeatSmoothedKernel ht U (x,y)).re)
    (f : UnitTorusDomain) (F : C(UnitTorus,ℝ)) (hf : ∀ᵐ x ∂ν, (f:UnitTorusL2) x = (F x:ℂ)) :
    let S := torusFourierHeat (L := 1) t ht.le
    |(⟪S f,U (S f)⟫_ℂ).re - (⟪unitVector,U unitVector⟫_ℂ).re * ‖(f:UnitTorusL2)‖^2| ≤
      (∫ y, ‖y‖^2 * |(physicalHeatSmoothedKernel ht U (0,y)).re|) *
        (2 * ‖(f:UnitTorusL2)‖*‖bareDomainOperator 1 f‖) := by
  intro S
  let V (z) := (physicalHeatSmoothedKernel ht U z).re
  have hc : Continuous V := Complex.continuous_re.comp (continuous_physicalHeatSmoothedKernel ht U)
  have he : (f:UnitTorusL2) = unitCoarseTestL2 F := by
    apply Lp.ext
    filter_upwards [hf,unitCoarseTestL2_ae_coe F] with y hy hy'
    exact hy.trans hy'.symm
  have hE : (⟪S f,U (S f)⟫_ℂ).re = ∫ y,
      (⟪torusTranslationIsometry y f,(f:UnitTorusL2)⟫_ℂ).re * V (0,y) := by
    refine Eq.trans ?_ (real_convolution F V hc hs f hf)
    rw [he]
    exact (integral_physicalHeatSmoothedKernel_continuousRealPair ht U F F).symm
  have hu : (⟪unitVector,U unitVector⟫_ℂ).re = ∫ y, V (0,y) := by
    refine Eq.trans ?_ (flat_mass hc hs 0).1.symm
    rw [show (∫ z, V z ∂ρ) = _ from integral_re
      ((continuous_physicalHeatSmoothedKernel ht U).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),integral_physicalHeatSmoothedKernel_eq_constant]
    rfl
  let A (y : UnitTorus) := (⟪torusTranslationIsometry y f,(f:UnitTorusL2)⟫_ℂ).re
  have ha : Continuous A := Complex.continuous_re.comp
    ((continuous_unitTorusTranslation (f:UnitTorusL2)).inner continuous_const)
  have hi {g : UnitTorus → ℝ} (c : Continuous g) : Integrable g ν :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp := hi (show Continuous (fun y => A y * V (0,y)) by fun_prop)
  have hz := hi (show Continuous (fun y => V (0,y)) by fun_prop)
  have hw := hi (show Continuous (fun y : UnitTorus => ‖y‖^2 * |V (0,y)|) by fun_prop)
  rw [hE,hu,← integral_mul_const,← integral_sub hp (hz.mul_const _),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_mul_const]
  refine integral_mono (hp.sub (hz.mul_const _)).norm (hw.mul_const _) fun y => ?_
  change ‖A y * V (0,y) - V (0,y) * ‖(f:UnitTorusL2)‖^2‖ ≤ _
  rw [mul_comm (V _),← sub_mul,Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul_of_nonneg_right (correlation_bound f y) (abs_nonneg _)).trans_eq (by unfold V; ring)

end Critical.Shield.Alarm.OffBall.Source.Mark
