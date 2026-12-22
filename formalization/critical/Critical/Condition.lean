import Critical.Physical
import Mathlib.MeasureTheory.Integral.Prod

/-! Disintegration of the detector with respect to the actual constant
coordinate of the unit-torus white noise. The residual field is independent
of a standard real Gaussian. -/
noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal InnerProductSpace FixedMass NNReal
namespace Critical
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
abbrev FieldSample := C(UnitTorus, ℂ)

def scoreAt (i : Cutoff) (c : ℝ) (p : FieldSample × ℝ) : ℝ :=
  detector (kernel16 (fixedMassInverseVersion 1 zero_lt_one i.strength i.ε (c-1)
    (p.1 + ContinuousMap.const UnitTorus (p.2 : ℂ))))

theorem scoreAt_measurable (i : Cutoff) (c : ℝ) : Measurable (scoreAt i c) :=
  detector_cont.measurable.comp <| kernel16_continuous.measurable.comp <|
    (measurable_fixedMassInverseVersion 1 zero_lt_one i.strength i.ε (c-1)).comp
      (show Continuous (fun p : FieldSample × ℝ =>
        p.1 + ContinuousMap.const UnitTorus (p.2 : ℂ)) from
        continuous_fst.add (continuous_unitTorusConstantNoise.comp continuous_snd)).measurable

theorem scoreAt_bound (i : Cutoff) (c : ℝ) (p : FieldSample × ℝ) :
    ‖scoreAt i c p‖ ≤ 1 := detector_bound _

def conditioned (i : Cutoff) (c : ℝ) (r : FieldSample) :=
  ∫ z : ℝ, scoreAt i c (r,z) ∂gaussianReal 0 1

theorem conditioned_measurable (i : Cutoff) (c : ℝ) : StronglyMeasurable (conditioned i c) :=
  (scoreAt_measurable i c).stronglyMeasurable.integral_prod_right'

theorem conditioned_bound (i : Cutoff) (c : ℝ) (r : FieldSample) :
    ‖conditioned i c r‖ ≤ 1 := by
  simpa [conditioned] using norm_integral_le_of_norm_le_const
    (μ := gaussianReal 0 1) (f := fun z => scoreAt i c (r,z))
    (.of_forall fun z => scoreAt_bound i c (r,z))

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def constantMode := W.evaluate (torusConstantNoiseTest 1)

def residual (i : Cutoff) (ω : Ω) :=
  φ.sample W i.ε ω - ContinuousMap.const UnitTorus (constantMode W ω : ℂ)

theorem residual_measurable (i : Cutoff) : Measurable (residual φ W i) := by
  have hc : Continuous (fun p : FieldSample × ℝ =>
      p.1 - ContinuousMap.const UnitTorus (p.2 : ℂ)) :=
    continuous_fst.sub (continuous_unitTorusConstantNoise.comp continuous_snd)
  exact hc.measurable.comp ((φ.measurable_sample W i.ε).prodMk (W.measurable_evaluate _))

def restLaw (i : Cutoff) := P.map (residual_measurable φ W i).aemeasurable

theorem constant_independent (i : Cutoff) :
    (P : Measure Ω).map (fun ω => (residual φ W i ω, constantMode W ω)) =
      (restLaw φ W i : Measure FieldSample).prod (gaussianReal 0 1) := by
  let c := torusConstantNoiseTest 1
  let m := microscopicNoiseTest i.positive φ.radius_nonneg
    φ.smooth.continuous.measurable φ.support φ.bounded
  have hc : ‖c‖ = 1 := by
    have h : ⟪c,c⟫_ℝ = 1 := torusConstantNoiseTest_inner_self (L := 1)
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg c]
  have hv (x : UnitTorus) :
      (fun ω => residual φ W i ω x) =ᵐ[(P : Measure Ω)]
        fun ω => (W.evaluate (m x - c) ω : ℂ) := by
    filter_upwards [φ.sample_ae W i.positive x, W.ae_evaluate_sub (m x) c] with ω hw he
    change φ.sample W i.ε ω x = (W.evaluate (m x) ω : ℂ) at hw
    simp only [residual, ContinuousMap.sub_apply, ContinuousMap.const_apply, hw, constantMode,
      c, ← Complex.ofReal_sub]
    exact congrArg Complex.ofReal he
  have ho (x : UnitTorus) : ⟪m x - c,c⟫_ℝ = 0 := by
    have h : ⟪m x,c⟫_ℝ = 1 := (real_inner_comm _ _).trans
      (unitTorusConstant_inner_microscopicNoiseTest i.positive φ.radius_nonneg
        (φ.smooth.of_le (by simp)) φ.support φ.bounded φ.mass x)
    rw [inner_sub_left, h, real_inner_self_eq_norm_sq, hc, one_pow, sub_self]
  have H := whiteNoise_orthogonal_continuous_prod W c (fun x => m x - c)
    (residual φ W i) (residual_measurable φ W i) hv ho
  rw [whiteNoise_eval_unitLaw W c hc, uvNormalMeasure_eq_gaussian] at H
  exact H

theorem score_conditioned (i : Cutoff) (c : ℝ) :
    score (physicalLaw φ W i c) =
      ∫ r, conditioned i c r ∂(restLaw φ W i : Measure FieldSample) := by
  have hm := (residual_measurable φ W i).prodMk
    (show Measurable (constantMode W) from W.measurable_evaluate _)
  have hi : Integrable (scoreAt i c)
      ((restLaw φ W i : Measure FieldSample).prod (gaussianReal 0 1)) :=
    (integrable_const (1 : ℝ)).mono' (scoreAt_measurable i c).aestronglyMeasurable
      (.of_forall (scoreAt_bound i c))
  rw [score_eq]
  unfold conditioned
  rw [← integral_prod _ hi, ← constant_independent, integral_map hm.aemeasurable
    (scoreAt_measurable i c).aestronglyMeasurable]
  simp only [scoreAt, residual, sub_add_cancel, kernel, inverse]
end Critical
