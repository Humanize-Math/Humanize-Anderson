import Critical.AlarmSourceVelocity

/-! Factor the anisotropic heat connector into four eighth-time
isotropic heat factors and a bounded multiplier. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set ShortTest
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

local instance : (volume : Measure UnitTorus).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 => (volume : Measure (AddCircle (1:ℝ))))
    (fun _ => volume) (fun _ => Measure.measurePreserving_neg
      (volume : Measure (AddCircle (1:ℝ))))).map_eq
set_option maxHeartbeats 920000


namespace Force
variable (a : RealAxis.HeatSymbol) (x : ℝ)

theorem eighth : 0 < radiusTime x/8 := by have := pos x; positivity
def T : UnitTorusOperator := torusFourierHeat _ (eighth x).le
def H (p : UnitTorus) : UnitTorusL2 := physicalHeatVector (eighth x) p

theorem h_cont : Continuous (H x) := continuous_physicalHeatVector _

theorem h_ae (u : UnitTorusL2) :
    ⇑(T x u) =ᵐ[(volume : Measure UnitTorus)] fun y => ⟪H x y,u⟫_ℂ :=
  physicalHeat_apply_eventuallyEq_inner _ _

theorem h_unit (p : UnitTorus) : ⟪H x p,unitVector⟫_ℂ = 1 := by
  rw [L2.inner_def]
  calc
    _ = ∫ y : UnitTorus, (compactTorusHeat4 1 (radiusTime x/8) (p-y):ℂ) := by
      apply integral_congr_ae
      filter_upwards [eventuallyEq_physicalHeatVector (eighth x) p,unit_ae] with y hy hu
      rw [H,hy,hu,RCLike.inner_apply,torusHeatKernel,Complex.conj_ofReal,one_mul]
    _ = 1 := by rw [integral_complex_ofReal,integral_sub_left_eq_self,compactTorusHeat4_mass _ (eighth x),
                      Complex.ofReal_one]

def residualSymbol (k : Grid 4) :=
  2*radiusTime x * Real.exp (-(radiusTime x)*(a.ω k - frequency k/2))

theorem residual_bound (k : Grid 4) : ‖(residualSymbol a x k:ℂ)‖ ≤ 2*radiusTime x := by
  have ht := Mass.pos x
  have hk : 1 + frequency k ≤ 2 * a.ω k := a.lower k
  rw [residualSymbol,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (by linarith only [hk])))

def residual : UnitTorusOperator :=
  torusFourierMultiplier (fun k => (residualSymbol a x k:ℂ)) (mul_pos zero_lt_two (pos x)).le
    (residual_bound a x)

def kernel : UnitTorus × UnitTorus → ℂ :=
  physicalHeatSmoothedKernel (eighth x) (residual a x)

theorem kernel_cont : Continuous (kernel a x) :=
  continuous_physicalHeatSmoothedKernel _ _

theorem factor (u : UnitTorusL2) :
    connector a x u = T x (T x (residual a x (T x (T x u)))) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [repr_connector,← coeff_eq,← coeff_eq,T,coeff_heat (eighth x),coeff_heat (eighth x),
    coeff_eq (residual _ _ _),residual,torusFourierMultiplier_repr,← coeff_eq _ k,
    coeff_heat (eighth x),coeff_heat (eighth x)]
  have he : multiplier a x k = Real.exp (-(radiusTime x/8)*frequency k) *
      (Real.exp (-(radiusTime x/8)*frequency k) * (residualSymbol a x k *
      (Real.exp (-(radiusTime x/8)*frequency k) * Real.exp (-(radiusTime x/8)*frequency k)))) := by
    rw [multiplier,freeHeatSymbol,residualSymbol,mul_assoc (2*radiusTime x),
      mul_left_comm _ (2*radiusTime x),mul_left_comm _ (2*radiusTime x)]
    simp only [← Real.exp_add]
    ring_nf
  rw [he]
  simp only [Complex.ofReal_mul,mul_assoc]

theorem resolve (u v : UnitTorusL2) :
    (∫ y : UnitTorus × UnitTorus, ⟪u,H x y.1⟫_ℂ * kernel a x y * ⟪H x y.2,v⟫_ℂ) =
      ⟪u,connector a x v⟫_ℂ := by
  have hc : Continuous (fun y : UnitTorus × UnitTorus =>
        ⟪u,H x y.1⟫_ℂ * kernel a x y * ⟪H x y.2,v⟫_ℂ) :=
    ((continuous_const.inner ((h_cont x).comp continuous_fst)).mul (kernel_cont a x)).mul
      (((h_cont x).comp continuous_snd).inner continuous_const)
  refine (integral_prod (μ := (volume : Measure UnitTorus)) (ν := volume) _
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).trans ?_
  rw [factor,T,← torusFourierHeat_inner_symmetric,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h_ae x u,h_ae x (residual a x (T x (T x v)))] with p hu hv
  change _ = ⟪T x u p,T x (residual a x (T x (T x v))) p⟫_ℂ
  rw [hu,hv,RCLike.inner_apply,inner_conj_symm,mul_comm]
  change _ = _ * ⟪physicalHeatVector (eighth x) p,
    residual a x (torusFourierHeat _ (eighth x).le (T x v))⟫_ℂ
  rw [← physicalHeatSmoothedKernel_integral_apply,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h_ae x v] with y hy
  rw [hy,mul_assoc]
  rfl

end Force
end Critical.Shield.Alarm.Mass
