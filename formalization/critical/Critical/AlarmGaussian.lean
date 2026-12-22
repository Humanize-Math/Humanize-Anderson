import Critical.AlarmSelect
import Critical.Resampling
import FixedMass.PhysicalCoarsePointGaussian
import FixedMass.PhysicalRareLinearTestSum

/-! Initial branch of the exponential selection. Each projection is
computed from the actual field with its resampled constant coefficient.
The rational combinations keep their exact covariance and the strength
is allowed to vary with the cutoff. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter
open scoped FixedMass ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)

def rawTest (g : ℝ) (ψ : C(UnitTorus,ℝ)) (F : FieldSample) :=
  g * ∫ x, ψ x * (F x).re

theorem rawTest_measurable (g : ℝ) (ψ : C(UnitTorus,ℝ)) : Measurable (rawTest g ψ) := by
  have hc : Continuous (fun p : FieldSample × UnitTorus => ψ p.2 * (p.1 p.2).re) :=
    (ψ.continuous.comp continuous_snd).mul (Complex.continuous_re.comp continuous_eval)
  exact measurable_const.mul hc.measurable.stronglyMeasurable.integral_prod_right'.measurable

def raw (ψ : C(UnitTorus,ℝ)) (z : Ω × ℝ) :=
  rawTest (coupling i.strength i.ε) ψ (Resampling.field φ W i z)

/-- The resampling can be performed before evaluating any finite
combination of test functions. -/
theorem raw_combination {I : Type} [Fintype I] (c : I → ℝ) (ψ : I → C(UnitTorus,ℝ))
    (θ : ℝ) :
    let X (z : Ω × ℝ) := ∑ j, c j * raw φ W i (ψ j) z
    let μ := (normalProduct P : Measure (Ω × ℝ))
    let F := ∑ j, c j • ψ j
    Integrable (fun z => Real.exp ((θ*i.length)*X z)) μ ∧
      Real.log (mgf X μ (θ*i.length))/i.length =
        θ^2/2 * i.strength^2 * ‖∫ x, F x • φ.test i.positive x‖^2 := by
  intro X μ F
  let g := coupling i.strength i.ε
  let T (f : FieldSample) := Real.exp ((θ*i.length)*(∑ j, c j * rawTest g (ψ j) f))
  have hm : Measurable T := (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (rawTest_measurable g (ψ j)))).exp
  have he : T ∘ φ.sample W i.ε =
      fun z => Real.exp ((θ*i.length)*microscopicGaussianPairing φ W i.ε g F z) := by
    funext z
    rw [show F = ∑ j, c j • ψ j from rfl,
      microscopicGaussianPairing_finset_sum φ W i.ε g Finset.univ c ψ z]
    rfl
  have hp := (φ.measurable_sample W i.ε).aemeasurable (μ := (P : Measure Ω))
  have hq := (Resampling.field_measurable φ W i).aemeasurable (μ := μ)
  constructor
  · have hi : Integrable (T ∘ φ.sample W i.ε) (P : Measure Ω) := by
      rw [he]
      exact integrable_exp_microscopicGaussianPairing φ W i.positive g F _
    have ht : Integrable T (μ.map (Resampling.field φ W i)) := by
      rw [Resampling.field_law]
      exact (integrable_map_measure hm.aestronglyMeasurable hp).mpr hi
    exact (integrable_map_measure hm.aestronglyMeasurable hq).mp ht
  · have hl := i.length_pos
    have hc : i.length*g^2 = i.strength^2 := by
      rw [show g = i.strength / Real.sqrt i.length from rfl,div_pow,Real.sq_sqrt hl.le]
      field_simp
    have hv : mgf X μ (θ*i.length) =
        ∫ z, Real.exp ((θ*i.length)*microscopicGaussianPairing φ W i.ε g F z) ∂(P : Measure Ω) := by
      rw [← he]
      change (∫ z, T (Resampling.field φ W i z) ∂μ) = ∫ z, T (φ.sample W i.ε z) ∂(P : Measure Ω)
      rw [← integral_map hq hm.aestronglyMeasurable,Resampling.field_law,
        integral_map hp hm.aestronglyMeasurable]
    rw [hv]
    simpa only [one_pow,mul_one,hc] using
      normalized_microscopicGaussianPairing_log_mgf φ W i.positive hl zero_lt_one θ g F

end Critical.Shield.Alarm

