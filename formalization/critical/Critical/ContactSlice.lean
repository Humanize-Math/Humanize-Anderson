import Critical.ContactLeg
import Critical.ContactCenter

/-! The heat-smoothed kernel in physical coordinates. With no
external Fourier weight this is the literal kernel of the centered
perturbation, sample by sample. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxRecDepth 3000
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)

variable {c : ℝ} (hc : c ≤ 1/4)

def core (ω : Ω) : UnitTorusOperator :=
  y.reserved hc * (y.rawSource Q b).W ω * y.reserved hc

def density (ω : Ω) (z : UnitTorus × UnitTorus) :=
  physicalHeatSmoothedKernel y.strip_pos (y.core Q b hc ω) z

theorem full_smoothing :
    let T := torusFourierHeat (L := 1) y.strip y.strip_pos.le
    let B := y.reserved (by norm_num : (0:ℝ) ≤ 1/4)
    T*B = y.a.F y.s ∧ B*T = y.a.F y.s := by
  intro T B
  have he (k : Grid 4) :
      torusHeatSymbol 1 y.strip k * (y.remainder 0 k : ℂ) = (y.a.bridge y.s k:ℂ) := by
    simpa only [neg_zero,zero_mul,Real.exp_zero,Complex.ofReal_one,one_mul] using y.symbol_split 0 k
  constructor
  · ext f : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    unfold T B
    rw [ContinuousLinearMap.mul_apply,torusFourierHeat_repr,reserved,
      torusFourierMultiplier_repr,← mul_assoc,he,F,torusFourierMultiplier_repr]
  · ext f : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    unfold T B
    rw [ContinuousLinearMap.mul_apply,reserved,torusFourierMultiplier_repr,
      torusFourierHeat_repr,← mul_assoc,mul_comm _ (torusHeatSymbol _ _ _),he,F,
      torusFourierMultiplier_repr]

private theorem smoothed_action {t : ℝ} (ht : 0 < t) (T : UnitTorusOperator) (f : UnitTorusL2) :
    ∀ᵐ z ∂(volume : Measure UnitTorus),
      (torusFourierHeat (L := 1) t ht.le * T * torusFourierHeat (L := 1) t ht.le) f z =
        ∫ v, physicalHeatSmoothedKernel ht T (z,v) * f v := by
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  filter_upwards [physicalHeatSmoothedKernel_is_integral_kernel ht T f] with z hz
  exact hz.symm

theorem spatial (ω : Ω) (f : UnitTorusL2) :
    ∀ᵐ z ∂(volume : Measure UnitTorus), (b.W ω f) z =
      ∫ v, y.density Q b (by norm_num : (0:ℝ) ≤ 1/4) ω (z,v) * f v := by
  let T := torusFourierHeat (L := 1) y.strip y.strip_pos.le
  let h₀ : (0:ℝ) ≤ 1/4 := by norm_num
  have he : b.W ω = T * y.core Q b h₀ ω * T := by
    obtain ⟨hl,hr⟩ := y.full_smoothing
    unfold core T
    rw [← mul_assoc,← mul_assoc,hl,mul_assoc _ (y.reserved h₀) _,hr,y.fluctuation_factor Q b]
  rw [he]
  unfold T density
  exact smoothed_action y.strip_pos (y.core Q b h₀ ω) f

theorem core_meas (f : UnitTorusL2) :
    Measurable (fun ω => y.core Q b hc ω f) :=
  (y.reserved hc).continuous.measurable.comp
    ((y.rawSource Q b).W_apply (measurable_const (a := y.reserved hc f)))

theorem measured_density :
    Measurable (Function.uncurry (y.density Q b hc)) := by
  have hm := measurable_uncurry_of_continuous_of_measurable
    (u := fun f ω => y.core Q b hc ω f) (fun ω => (y.core Q b hc ω).continuous) (y.core_meas Q b hc)
  let v := physicalHeatVector (L := 1) y.strip_pos
  have hv : Measurable v := (continuous_physicalHeatVector _).measurable
  have hh : Continuous (fun p : UnitTorusL2 × UnitTorusL2 => ⟪p.1,p.2⟫_ℂ) :=
    continuous_fst.inner continuous_snd
  exact hh.measurable.comp ((hv.comp measurable_snd.fst).prodMk
    (hm.comp ((hv.comp measurable_snd.snd).prodMk measurable_fst)))

theorem density_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ω z, ‖y.density Q b hc ω z‖ ≤ B := by
  obtain ⟨D,hD,hh⟩ := exists_norm_physicalHeatSmoothedKernel_le y.strip_pos
  let A := y.reserved hc
  let E := y.S*(y.S/δ + y.S) + ‖(y.rawSource Q b).M‖
  have h₀ := y.positive
  have h₁ := y.pos
  refine ⟨D*(‖A‖*E*‖A‖),by unfold E; positivity,fun ω z => (hh _ _).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hD
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) (norm_nonneg _))
  exact (norm_sub_le _ _).trans (add_le_add (y.raw_bound ω) le_rfl)

end Critical.Trajectory.FirstContact.Contact
