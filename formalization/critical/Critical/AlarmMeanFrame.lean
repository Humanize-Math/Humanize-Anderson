import Critical.AlarmMeanTensors
import Critical.TranslateFrame
import Critical.StaySup
import FixedMass.PhysicalHeatKernelForm

/-! Relative correlations of the heat-smoothed random column of the
effective potential. Modewise testing costs only the physical L¹ norm. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass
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

def volumeCost (u : UnitTorusL2) := ∫ x, ‖u x‖

theorem volumeCost_pos (u : UnitTorusL2) : 0 ≤ volumeCost u :=
  integral_nonneg fun _ => norm_nonneg _

theorem coeff_le (u : UnitTorusL2) (k : Grid 4) : ‖coeff u k‖ ≤ volumeCost u := by
  rw [coeff,L2.inner_def]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards [torusOperatorMode_coe (L := 1) k] with x hx
  rw [hx,RCLike.inner_apply,norm_mul,Complex.norm_conj]
  have he : ‖torusOperatorModeFn 1 k x‖ = 1 := by
    simp [torusOperatorModeFn,norm_prod,Circle.norm_coe]
  rw [he,mul_one]

theorem coeff_eq (u : UnitTorusL2) (k : Grid 4) :
    coeff u k = (torusOperatorFourierBasis 1).repr u k := by
  rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
  rfl

theorem coeff_heat {t : ℝ} (ht : 0 < t) (u : UnitTorusL2) (k : Grid 4) :
    coeff (torusFourierHeat t ht.le u) k =
      (Real.exp (-t*frequency k) : ℂ)*coeff u k := by
  rw [coeff_eq,torusFourierHeat_repr,coeff_eq,torusHeatSymbol,neg_mul,Complex.ofReal_exp,
    Complex.ofReal_neg]
  rfl

theorem coeff_diagonal {t : ℝ} (ht : 0 < t) (k : Grid 4) :
    coeff (physicalHeatVector ht 0) k = (Real.exp (-t*frequency k) : ℂ) := by
  have hh : ⟪physicalHeatVector ht (0:UnitTorus),torusOperatorMode 1 k⟫_ℂ =
      torusHeatSymbol 1 t k := by
    rw [L2.inner_def]
    calc
      _ = ∫ y : UnitTorus, (compactTorusHeat4 1 t (0-y) : ℂ) * torusOperatorModeFn 1 k y := by
        apply integral_congr_ae
        filter_upwards [eventuallyEq_physicalHeatVector ht (0:UnitTorus),
          torusOperatorMode_coe (L := 1) k] with y hy hk
        rw [hy,hk,RCLike.inner_apply]
        simp [torusHeatKernel,mul_comm,Complex.conj_ofReal]
      _ = ∫ y : UnitTorus, (compactTorusHeat4 1 t y : ℂ) * torusOperatorModeFn 1 k (0-y) := by
        rw [← integral_sub_left_eq_self (fun y : UnitTorus =>
          (compactTorusHeat4 1 t y : ℂ) * torusOperatorModeFn 1 k (0-y)) volume 0]
        simp
      _ = _ := by
        simp_rw [torusOperatorModeFn_sub,show torusOperatorModeFn 1 k (0:UnitTorus) = 1 by
          simp [torusOperatorModeFn],one_mul]
        rw [compactTorusHeat4_fourierMultiplier 1 ht]
        rfl
  have hh' : torusHeatSymbol 1 t k = (Real.exp (-t*frequency k) : ℂ) := by
    rw [torusHeatSymbol,neg_mul,Complex.ofReal_exp,Complex.ofReal_neg]
    rfl
  rw [coeff,← inner_conj_symm,hh,hh',Complex.conj_ofReal]

def auto (u : UnitTorusL2) := ShortTest.correlation u u

theorem auto_bound (u : UnitTorusL2) : ‖auto u‖ ≤ ‖u‖^2 := by
  apply Stay.Source.supBall_norm (sq_nonneg _)
  filter_upwards [ShortTest.correlation_ae u u] with x hx
  rw [auto,hx]
  exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map,sq])

theorem auto_coeff (u : UnitTorusL2) (k : Grid 4) :
    coeff (auto u) k = ((‖coeff u k‖^2 : ℝ):ℂ) := by
  rw [auto,coeff_eq,ShortTest.correlation_repr,coeff_eq,mul_comm,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

theorem measurable_auto : Measurable auto := by
  apply Stay.Source.measurable_by_fourier
  intro k
  simp_rw [← coeff_eq,auto_coeff]
  exact Complex.continuous_ofReal.measurable.comp
    (((innerSL ℂ (torusOperatorMode 1 k)).measurable).norm.pow_const 2)

end Critical.Shield.Alarm.Mass
