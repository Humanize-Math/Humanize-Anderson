import Critical.TangentColumnOrbit
import Critical.TangentColumnIdentity

/-! A shifted tape rotates an incoming Fourier wave by a phase. -/
noncomputable section
namespace Critical.Tangent.Cubic.Warm
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 370000
local notation "I" => PAM4D.Grid 4
local notation "H" => UnitTorusL2
local notation "ν₀" => (volume : Measure UnitTorus)
local notation "χ₀" => torusOperatorModeFn 1

variable {Z D : Type} [MeasurableSpace Z] [MeasurableSpace D] {μ : Measure Z}
open Tangent.Even


theorem column_moment [IsFiniteMeasure μ] {Y : Z → H} {t C B : ℝ} (k : I)
    (r : Action μ D) (F : D → H) (hm : Measurable F) (hy : ∀ z, Y z = F (r.read z))
    (hf : ∀ a x, torusTranslationIsometry a (F x) = conj (χ₀ k a) • F (r.shift a x))
    (hh : ∀ z, ‖Y z‖ ≤ C) (h : Capped μ 2 (fun z => wash t (Y z)) B)
    (p : UnitTorus) : Capped μ 2 (fun z => ⟪waveTest t p,Y z⟫_ℂ) B := by
  have he : Y = F ∘ r.read := funext hy
  refine point_energy (he.symm ▸ (hm.comp r.meas)) hh h ?_ p
  intro u v
  let f (q : UnitTorus) (x : D) := ‖⟪waveTest t q,F x⟫_ℂ‖^2
  have hfm (q : UnitTorus) : Measurable (f q) :=
    (((innerSL ℂ (waveTest t q)).measurable.comp hm).norm.pow_const _)
  let a := v-u
  have hu (x : D) : f u x = f v (r.shift a x) := by
    have hu : torusTranslationIsometry a (waveTest t u) = waveTest t v := by
      unfold waveTest
      rw [physicalHeatVector_translate,sub_add_cancel]
    have hn : ‖χ₀ k a‖ = 1 := by simp [torusOperatorModeFn,norm_prod,Circle.norm_coe]
    unfold f
    rw [← (torusTranslationIsometry a).inner_map_map (waveTest t u),hu,hf,
      inner_smul_right,norm_mul,Complex.norm_conj,hn,one_mul]
  simp_rw [hy]
  change (∫ z, f u (r.read z) ∂μ) = ∫ z, f v (r.read z) ∂μ
  rw [← integral_map r.meas.aemeasurable (hfm u).aestronglyMeasurable,
    ← integral_map r.meas.aemeasurable (hfm v).aestronglyMeasurable]
  simp_rw [hu]
  rw [← integral_map (r.law a).measurable.aemeasurable (hfm v).aestronglyMeasurable,
    (r.law a).map_eq]

theorem column_character (k : I) (z : UnitTorus) :
    torusTranslationIsometry z (torusOperatorMode 1 k) =
      conj (χ₀ k z) • torusOperatorMode 1 k := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext l
  rw [Stay.repr_shift,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  by_cases hl : l = k
  · rw [hl]
  · rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
      (torusOperatorMode_orthonormal 1).inner_eq_zero hl,mul_zero,mul_zero]

end Critical.Tangent.Cubic.Warm
