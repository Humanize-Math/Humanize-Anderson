import FixedMass.PhysicalInverseGaussian
import FixedMass.MassShift

open MeasureTheory ProbabilityTheory PAM4D
open scoped InnerProductSpace
noncomputable section
namespace FixedMass
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Separate the constant mode in a linear observation of two independent copies. -/
theorem split_gaussian_probe (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (u v : RealTorusL2) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (μ.prod (gaussianReal 0 1)).map (fun x : ℝ × ℝ =>
        (x.2, x.1 + x.2 * ⟪unitConstantMode,u⟫_ℝ)) =
      (P.prod P).map (fun ω => (W.evaluate (torusConstantNoiseTest 1) ω.1,
        W.evaluate u ω.1 + W.evaluate v ω.2)) := by
  let c := torusConstantNoiseTest 1
  let r := ⟪unitConstantMode,u⟫_ℝ
  let w := u - r • c
  have he : c = unitConstantMode := by
    apply Lp.ext
    filter_upwards [torusConstantNoiseTest_coe (L := 1), unitConstantMode_coe] with x hx hy
    simpa [hy] using hx
  have hc : ⟪c,c⟫_ℝ = 1 := torusConstantNoiseTest_inner_self (L := 1)
  have ho : ⟪w,c⟫_ℝ = 0 := by
    rw [show w = u - r • c from rfl, inner_sub_left, real_inner_smul_left, hc,
      mul_one, real_inner_comm c u, he]
    exact sub_self _
  have hn : ‖c‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hc
    nlinarith [norm_nonneg c]
  let R (ω : Ω) (_ : Unit) := W.evaluate w ω
  let ν := P.map R
  have hR : Measurable R := measurable_pi_lambda _ fun _ => W.measurable_evaluate _
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map hR.aemeasurable
  have hpair : MeasurePreserving (fun ω => (R ω, W.evaluate c ω))
      P (ν.prod (gaussianReal 0 1)) := by
    refine ⟨hR.prodMk (W.measurable_evaluate _), ?_⟩
    have h := whiteNoise_orthogonal_finite_prod W (fun _ : Unit => w) c (fun _ => ho)
    rw [whiteNoise_eval_unitLaw W c hn, uvNormalMeasure_eq_gaussian] at h
    exact h
  let H (p : Ω × (Unit → ℝ)) := p.2 () + W.evaluate v p.1
  have hH : Measurable H := ((measurable_pi_apply ()).comp measurable_snd).add
    ((W.measurable_evaluate _).comp measurable_fst)
  let μ := (P.prod ν).map H
  have hM : MeasurePreserving H (P.prod ν) μ := ⟨hH,rfl⟩
  have hS : MeasurePreserving Prod.swap (P.prod P) (P.prod P) := Measure.measurePreserving_swap
  have hD := ((hM.prod (MeasurePreserving.id (gaussianReal 0 1))).comp
    ((measurePreserving_prodAssoc P ν (gaussianReal 0 1)).symm _)).comp
      (((MeasurePreserving.id P).prod hpair).comp hS)
  refine ⟨μ, isProbabilityMeasure_map hH.aemeasurable, ?_⟩
  let A (x : ℝ × ℝ) := (x.2, x.1 + x.2 * r)
  have hA : Measurable A := measurable_snd.prodMk (measurable_fst.add (measurable_snd.mul_const _))
  change (μ.prod (gaussianReal 0 1)).map A = _
  rw [← hD.map_eq, Measure.map_map hA hD.measurable]
  apply Measure.map_congr
  have ha : ∀ᵐ ω ∂P, W.evaluate w ω = W.evaluate u ω - r * W.evaluate c ω := by
    filter_upwards [W.ae_evaluate_sub u (r • c), whiteNoise_ae_evaluate_real_smul W r c]
      with ω h₁ h₂
    exact h₁.symm.trans (congrArg (W.evaluate u ω - ·) h₂.symm)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha] with ω hω
  refine Prod.ext rfl ?_
  change W.evaluate w ω.1 + W.evaluate v ω.2 + W.evaluate c ω.1 * r =
    W.evaluate u ω.1 + W.evaluate v ω.2
  rw [hω]
  ring

end FixedMass
