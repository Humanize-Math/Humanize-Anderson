import Critical.AlarmMassConnector
import FixedMass.ScreeningCorrectionKernel

/-! Spectral form of the connected split. The interchange with the
sample integral needs only the cutoff-dependent operator bound and
the summability of the connector. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass
open scoped FixedMass InnerProductSpace

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 780000

def multiplier (a : RealAxis.HeatSymbol) (x : ℝ) (k : Grid 4) :=
  2*radiusTime x * freeHeatSymbol (radiusTime x) (a.ω k)

theorem multiplier_pos (a : RealAxis.HeatSymbol) (x : ℝ) (k : Grid 4) :
    0 < multiplier a x k :=
  mul_pos (mul_pos zero_lt_two (pos x)) (Real.exp_pos _)

theorem multiplier_sum (a : RealAxis.HeatSymbol) (x : ℝ) : Summable (multiplier a x) := by
  let t := radiusTime x
  have ht := pos x
  have hs := (heatConnectorWeight_summable (m := 1) (half_pos ht)).mul_left 2
  refine Summable.of_nonneg_of_le (fun k => (multiplier_pos a x k).le) ?_ hs
  intro k
  have hk : massiveFrequency 1 k ≤ 2*a.ω k := a.lower k
  change 2*t * freeHeatSymbol t (a.ω k) ≤ 2 * heatConnectorWeight 1 (t/2) k
  rw [heatConnectorWeight,← mul_assoc,show (2:ℝ)*(2*(t/2)) = 2*t by ring]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ t from ht.le)]))
      (mul_nonneg zero_le_two ht.le)

def coeff (u : UnitTorusL2) (k : Grid 4) := ⟪torusOperatorMode 1 k,u⟫_ℂ

theorem energy_sum (a : RealAxis.HeatSymbol) (x : ℝ) (u : UnitTorusL2) :
    HasSum (fun k => multiplier a x k * ‖coeff u k‖^2) (⟪u,connector a x u⟫_ℂ).re := by
  let e := (torusOperatorFourierBasis 1).repr
  have hh : HasSum (fun k : Grid 4 => ⟪e u k,e (connector a x u) k⟫_ℂ)
      ⟪e u,e (connector a x u)⟫_ℂ := lp.hasSum_inner _ _
  rw [← e.inner_map_map u]
  apply (hh.mapL Complex.reCLM).congr_fun
  intro k
  have h₁ : coeff u k = e u k := by
    rw [coeff,show e = (torusOperatorFourierBasis 1).repr from rfl,
      HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
  have h₂ : e (connector a x u) k = (multiplier a x k : ℂ) • e u k := by
    unfold e
    rw [connector,ContinuousLinearMap.smul_apply,← Complex.coe_smul,map_smul,
      lp.coeFn_smul,Pi.smul_apply,heat_repr a (pos x),smul_eq_mul,smul_eq_mul,
      ← mul_assoc,← Complex.ofReal_mul,multiplier]
  change _ = (⟪e u k,e (connector a x u) k⟫_ℂ).re
  rw [h₂,inner_smul_right,Complex.re_ofReal_mul,h₁]
  exact congrArg (_ * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (e u k))

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {V : Z → UnitTorusOperator}

def component (μ : Measure Z) (V : Z → UnitTorusOperator) (k : Grid 4) :=
  let m := ∫ z, Kernel.constant V z ∂μ
  ∫ z, (Kernel.constant V z - m) * ‖coeff (V z unitVector - (m:ℂ) • unitVector) k‖^2 ∂μ

theorem triple_sum (μ : Measure Z) [IsProbabilityMeasure μ]
    (a : RealAxis.HeatSymbol) (x : ℝ)
    (hm : Measurable (fun z => V z unitVector))
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ z, ‖V z‖ ≤ B) :
    HasSum (fun k => multiplier a x k * component μ V k) (triple μ V a x) := by
  let m := ∫ z, Kernel.constant V z ∂μ
  let v (z : Z) := V z unitVector - (m:ℂ) • unitVector
  let C := B+|m|
  have hc : 0 ≤ C := add_nonneg hb (abs_nonneg _)
  have he : ‖unitVector‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _
  have hv (z : Z) : ‖v z‖ ≤ C := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact ((V z).le_opNorm _).trans (by rw [he,mul_one]; exact h z)
    · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,he,mul_one]
  have hk (z : Z) : |Kernel.constant V z - m| ≤ C := by
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm unitVector _).trans
      (by rw [he,one_mul]; exact ((V z).le_opNorm _).trans (by rw [he,mul_one]; exact h z)))
  let F (k : Grid 4) (z : Z) := multiplier a x k *
    ((Kernel.constant V z - m) * ‖coeff (v z) k‖^2)
  have meas (k : Grid 4) : Measurable (F k) := by
    have hg : Measurable (Kernel.constant V) :=
      Complex.continuous_re.measurable.comp ((innerSL ℂ unitVector).measurable.comp hm)
    have hq : Measurable (fun z => coeff (v z) k) :=
      (innerSL ℂ (torusOperatorMode 1 k)).measurable.comp ((continuous_id.sub continuous_const).measurable.comp hm)
    exact measurable_const.mul ((hg.sub measurable_const).mul (hq.norm.pow_const _))
  have hs : HasSum (fun k => ∫ z, F k z ∂μ) (triple μ V a x) := by
    refine hasSum_integral_of_dominated_convergence (F := F)
      (fun k _ => multiplier a x k * (C*C^2)) (fun k => (meas k).aestronglyMeasurable)
      ?_ (.of_forall fun _ => (multiplier_sum a x).mul_right _)
      (integrable_const _) ?_
    · intro k
      filter_upwards with z
      unfold F
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (multiplier_pos a x k),
        abs_of_nonneg (sq_nonneg ‖coeff (v z) k‖)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul (hk z) ?_ (sq_nonneg _) hc)
        (multiplier_pos a x k).le
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      exact (norm_inner_le_norm _ _).trans (by
        rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]; exact hv z)
    · filter_upwards with z
      apply ((energy_sum a x (v z)).mul_left (Kernel.constant V z - m)).congr_fun
      intro k
      unfold F
      ring
  simpa only [F,integral_const_mul] using hs

end Critical.Shield.Alarm.Mass
