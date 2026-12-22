import Critical.AlarmMeanFrame

/-! The two physical relative-coordinate marginals obtained by testing
all but two ends against the constant function. The third marginal
has one additional centered scalar factor. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 920000

variable {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (V : Z → UnitTorusOperator)

def smoothColumn (x : ℝ) (z : Z) :=
  torusFourierHeat (radiusTime x/8) (by have := pos x; positivity)
    (V z unitVector - (Complex.ofReal (∫ y, Kernel.constant V y ∂μ)) • unitVector)

def marginal (x : ℝ) (w : Z → ℝ) : UnitTorusL2 :=
  ∫ z, (w z:ℂ) • auto (smoothColumn μ V x z) ∂μ

def covariant (x : ℝ) := marginal μ V x (fun _ => 1)
def connectedThird (x : ℝ) := marginal μ V x
  (fun z => Kernel.constant V z - ∫ y, Kernel.constant V y ∂μ)

def fog (x : ℝ) (k : Grid 4) :=
  Real.exp (-(radiusTime x/4)*frequency k)

def diagonal (x : ℝ) : UnitTorusL2 :=
  physicalHeatVector (show 0 < radiusTime x/4 by have := pos x; positivity) 0

def central (a : RealAxis.HeatSymbol) (x : ℝ) : UnitTorusL2 :=
  (4:ℂ) • green a (radiusTime x) (diagonal x) +
    ((2*link a x 0:ℝ):ℂ) • diagonal x

theorem central_coeff (a : RealAxis.HeatSymbol) (x : ℝ) (k : Grid 4) :
    coeff (central a x) k = ((fog x k * wick a x k:ℝ):ℂ) := by
  have hd : (torusOperatorFourierBasis 1).repr (diagonal x) k = (fog x k:ℂ) :=
    (coeff_eq _ _).symm.trans (coeff_diagonal _ _)
  rw [coeff_eq,central,map_add,map_smul,map_smul,lp.coeFn_add,lp.coeFn_smul,lp.coeFn_smul,
    Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,green_repr a (pos x),hd]
  simp only [wick,link,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_ofNat]
  ring

variable {V} (hm : Measurable (fun z => V z unitVector))
    {B : ℝ} (h : ∀ z, ‖V z‖ ≤ B)
include hm h

theorem marginal_coeff (x : ℝ) {w : Z → ℝ}
    (hw : Measurable w) {M : ℝ} (hu : ∀ z, |w z| ≤ M) (k : Grid 4) :
    coeff (marginal μ V x w) k = ((fog x k *
      (∫ z, w z * ‖coeff (V z unitVector - (Complex.ofReal (∫ y, Kernel.constant V y ∂μ)) •
        unitVector) k‖^2 ∂μ):ℝ):ℂ) := by
  let m := ∫ z, Kernel.constant V z ∂μ
  let C := B+|m|
  have he : ‖unitVector‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _
  have hv (z : Z) : ‖smoothColumn μ V x z‖ ≤ C := by
    refine ((torusFourierHeat _ _).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (torusFourierHeat_norm_le _ _)).trans ?_)
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact ((V z).le_opNorm _).trans (by rw [he,mul_one]; exact h z)
    · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,he,mul_one]
  have hv' : Measurable (smoothColumn μ V x) :=
    (torusFourierHeat _ _).continuous.measurable.comp (hm.sub measurable_const)
  have hi : Integrable (fun z => (w z:ℂ) • auto (smoothColumn μ V x z)) μ := by
    refine (integrable_const (M*C^2)).mono'
      ((Complex.continuous_ofReal.measurable.comp hw).smul (measurable_auto.comp hv')).aestronglyMeasurable ?_
    filter_upwards with z
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hu z) ((auto_bound _).trans (pow_le_pow_left₀ (norm_nonneg _) (hv z) 2))
      (norm_nonneg _) ((abs_nonneg _).trans (hu z))
  rw [coeff,marginal,← integral_inner hi,← integral_const_mul,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with z
  rw [inner_smul_right,← coeff,auto_coeff,smoothColumn,
    coeff_heat (show 0 < radiusTime x/8 by have := pos x; positivity),norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow,
    sq (Real.exp _),← Real.exp_add,show -(radiusTime x/8)*frequency k+
      -(radiusTime x/8)*frequency k = -(radiusTime x/4)*frequency k by ring]
  unfold fog
  simp only [Complex.ofReal_mul]
  ring

theorem covariant_coeff (x : ℝ) (k : Grid 4) :
    coeff (covariant μ V x) k = ((fog x k * second μ V k:ℝ):ℂ) := by
  simpa only [covariant,second,one_mul] using
    marginal_coeff μ hm h x (w := fun _ => 1) measurable_const (fun _ => le_refl |(1:ℝ)|) k

theorem connected_coeff (x : ℝ) (k : Grid 4) :
    coeff (connectedThird μ V x) k = ((fog x k * component μ V k:ℝ):ℂ) := by
  have he : ‖unitVector‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _
  have hg : Measurable (Kernel.constant V) :=
    Complex.continuous_re.measurable.comp ((innerSL ℂ unitVector).measurable.comp hm)
  refine marginal_coeff μ hm h x (w := fun z => Kernel.constant V z - ∫ y, Kernel.constant V y ∂μ) (hg.sub measurable_const)
    (M := B+|∫ z, Kernel.constant V z ∂μ|) ?_ k
  intro z
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm unitVector _).trans
    (by rw [he,one_mul]; exact ((V z).le_opNorm _).trans (by rw [he,mul_one]; exact h z)))

end Critical.Shield.Alarm.Mass
