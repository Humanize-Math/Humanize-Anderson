import Critical.AlarmColumnProfile
import Critical.AlarmTransportColumn

/-! Spatial form of the smoothed centered column. Its spatial
integral is exactly the centered constant mode of the same sample.
The measurable representative allows all products to be evaluated
without choosing a common exceptional set of L² representatives. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set ShortTest
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

set_option maxHeartbeats 920000


variable {Z : Type} [MeasurableSpace Z] (μ : Measure Z)

def centeredColumn (V : Z → UnitTorusOperator) (z : Z) :=
  V z unitVector - (Complex.ofReal (∫ w, Kernel.constant V w ∂μ)) • unitVector

def evaluation (V : Z → UnitTorusOperator) (x : ℝ) (z : Z) (p : UnitTorus) :=
  unitHeat (show 0 < radiusTime x/8 by have := pos x; positivity) (centeredColumn μ V z) p

theorem evaluation_ae (V : Z → UnitTorusOperator) (x : ℝ) (z : Z) :
    ⇑(smoothColumn μ V x z) =ᵐ[(volume : Measure UnitTorus)] evaluation μ V x z :=
  physicalHeat_apply_eventuallyEq_inner (show 0 < radiusTime x/8 by have := pos x; positivity) (centeredColumn μ V z)

structure Observable (V : Z → UnitTorusOperator) : Prop where
  meas : Measurable (fun z => V z unitVector)
  bound : ∃ B, ∀ z, ‖V z‖ ≤ B
  sym : ∀ z, ⟪V z unitVector,unitVector⟫_ℂ = ⟪unitVector,V z unitVector⟫_ℂ

namespace Observable
variable {V : Z → UnitTorusOperator} (h : Observable V)

include h

theorem center_mode (z : Z) : coeff (centeredColumn μ V z) 0 = (centeredMode μ V z:ℂ) := by
  have hc : ⟪unitVector,V z unitVector⟫_ℂ = (Kernel.constant V z:ℂ) := by
    have hw : conj ⟪unitVector,V z unitVector⟫_ℂ = ⟪unitVector,V z unitVector⟫_ℂ :=
      (inner_conj_symm _ _).trans (h.sym z)
    have hi := congrArg Complex.im hw
    rw [Complex.conj_im] at hi
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im]
      linarith only [hi]
  rw [coeff,centeredColumn,inner_sub_right,inner_smul_right,
    show torusOperatorMode 1 0 = unitVector from rfl,inner_self_eq_norm_sq_to_K,
    show ‖unitVector‖ = 1 from (torusOperatorMode_orthonormal 1).norm_eq_one _,
    RCLike.ofReal_one,one_pow,mul_one,hc,centeredMode,Complex.ofReal_sub]

theorem evaluation_integral (x : ℝ) (z : Z) :
    (∫ p, evaluation μ V x z p) = (centeredMode μ V z:ℂ) := by
  have ht : 0 < radiusTime x/8 := by have := pos x; positivity
  rw [integral_congr_ae (evaluation_ae μ V x z).symm,← coeff_zero,smoothColumn,
    coeff_heat ht,show frequency 0 = 0 by simp [frequency,squareSum,periodicFrequency,gridPoint],
    mul_zero,Real.exp_zero,Complex.ofReal_one,one_mul]
  exact h.center_mode μ z

theorem column_bound : ∃ B, ∀ z, ‖centeredColumn μ V z‖ ≤ B := by
  obtain ⟨B,hB⟩ := h.bound
  refine ⟨B+|∫ z, Kernel.constant V z ∂μ|, fun z => ?_⟩
  have he : ‖unitVector‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact ((V z).le_opNorm _).trans (by rw [he,mul_one]; exact hB z)
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,he,mul_one]

theorem column_meas : Measurable (centeredColumn μ V) :=
  h.meas.sub measurable_const

theorem center_bound : ∃ B, ∀ z, |centeredMode μ V z| ≤ B := by
  obtain ⟨B,hB⟩ := h.column_bound μ
  refine ⟨B,fun z => ?_⟩
  rw [← Real.norm_eq_abs,← Complex.norm_real,← h.center_mode μ]
  exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans (by
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]
    exact hB z)

theorem center_meas : Measurable (centeredMode μ V) :=
  (Complex.continuous_re.measurable.comp ((innerSL ℂ unitVector).measurable.comp h.meas)).sub
    measurable_const

theorem eval_meas (x : ℝ) : Measurable (Function.uncurry (evaluation μ V x)) :=
  (show Continuous (fun p : UnitTorusL2 × UnitTorusL2 => ⟪p.1,p.2⟫_ℂ) from
    continuous_fst.inner continuous_snd).measurable.comp
      (((continuous_physicalHeatVector (L := 1) (show 0 < radiusTime x/8 by have := pos x; positivity)).measurable.comp
        measurable_snd).prodMk ((h.column_meas μ).comp measurable_fst))

theorem eval_bound (x : ℝ) : ∃ B, 0 ≤ B ∧ ∀ z p, ‖evaluation μ V x z p‖ ≤ B := by
  have ht : 0 < radiusTime x/8 := by have := pos x; positivity
  obtain ⟨C,hC⟩ := (isCompact_range (continuous_physicalHeatVector (L := 1) ht).norm).bddAbove
  obtain ⟨B,hB⟩ := h.column_bound μ
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC (Set.mem_range_self 0))
  refine ⟨C*|B|,by positivity,fun z p => ?_⟩
  exact (norm_inner_le_norm (𝕜 := ℂ) (physicalHeatVector ht p) (centeredColumn μ V z)).trans
    (mul_le_mul (hC (Set.mem_range_self p)) ((hB z).trans (le_abs_self _)) (norm_nonneg _) hc)

variable [IsProbabilityMeasure μ]

theorem marginal_ae (x : ℝ) {w : Z → ℝ} (hw : Measurable w)
    {B : ℝ} (hb : ∀ z, |w z| ≤ B) :
    ⇑(marginal μ V x w) =ᵐ[(volume : Measure UnitTorus)] fun p =>
      ∫ z, (w z:ℂ) * (∫ q, evaluation μ V x z q * conj (evaluation μ V x z (q-p))) ∂μ := by
  obtain ⟨C,hC⟩ := h.column_bound μ
  have hv (z : Z) : ‖smoothColumn μ V x z‖ ≤ C := by
    exact ((torusFourierHeat _ _).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (torusFourierHeat_norm_le _ _)).trans (hC z))
  have hm : Measurable (smoothColumn μ V x) :=
    (torusFourierHeat _ _).measurable.comp (h.column_meas μ)
  refine (profileC_average (μ := μ) hm hv hw hb).trans (.of_forall fun p => ?_)
  apply integral_congr_ae
  filter_upwards with z
  rw [profileC_eq _ (evaluation_ae μ V x z)]

end Observable
end Critical.Shield.Alarm.Mass
