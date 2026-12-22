import Critical.MaskSites
import FixedMass.QuadraticTightnessTerminalCumulants
import Mathlib.Probability.Variance

/-! The fresh coefficient is a standard Gaussian even after the
auxiliary tape has been attached. Its moments are transported from
the unit constant white-noise test before resampling. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass
open scoped FixedMass InnerProductSpace

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def linear (i : Cutoff) (z : Space Ω) := coupling i.strength i.ε * z.2

include W in
theorem gaussian (i : Cutoff) :
    MemLp (linear i) 2 (law P : Measure (Space Ω)) ∧
    variance (linear i) (law P : Measure (Space Ω)) = i.strength^2/i.length := by
  let c := torusConstantNoiseTest 1
  let μ := (law P : Measure (Space Ω))
  have hi : ⟪c,c⟫_ℝ = 1 := torusConstantNoiseTest_inner_self (L := 1)
  have hc : ‖c‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hi
    nlinarith [norm_nonneg c]
  have hm : μ.map Prod.snd = (P : Measure Ω).map (W.evaluate c) := by
    change ((Seed.product P : Measure (ℕ → Ω)).prod (gaussianReal 0 1)).map Prod.snd = _
    rw [Measure.map_snd_prod,measure_univ,one_smul,whiteNoise_eval_unitLaw W c hc,
      uvNormalMeasure_eq_gaussian]
  have hmap (f : ℝ → ℝ) (hf : Measurable f) :
      (∫ z, f z.2 ∂μ) = ∫ z, f (W.evaluate c z) ∂(P : Measure Ω) := by
    rw [← integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,hm,
      integral_map (W.measurable_evaluate c).aemeasurable hf.aestronglyMeasurable]
  have hn : MemLp (Prod.snd : Space Ω → ℝ) 2 μ := by
    apply (memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable).mpr
    let q (x : ℝ) := x^2
    have hq : Measurable q := measurable_id.pow_const _
    have hl : Integrable q ((P : Measure Ω).map (W.evaluate c)) :=
      (integrable_map_measure hq.aestronglyMeasurable
        (W.measurable_evaluate c).aemeasurable).mpr (whiteNoise_terminal_memLp_two W c).integrable_sq
    rw [← hm] at hl
    exact (integrable_map_measure hq.aestronglyMeasurable measurable_snd.aemeasurable).mp hl
  have hm₀ : (∫ z, z.2 ∂μ) = 0 :=
    (hmap id measurable_id).trans (whiteNoise_terminalMean_eq_zero W c)
  have hv : variance (Prod.snd : Space Ω → ℝ) μ = 1 := by
    rw [variance_def' hn]
    change (∫ z, z.2^2 ∂μ) - (∫ z, z.2 ∂μ)^2 = 1
    rw [hmap (fun x => x^2) (measurable_id.pow_const _),hm₀,
      zero_pow (by decide : 2 ≠ 0),sub_zero]
    simpa only [sq,hi] using W.integral_noise_product c c
  refine ⟨hn.const_mul _,?_⟩
  unfold linear
  rw [variance_mul,hv,mul_one]
  rw [show coupling i.strength i.ε = i.strength/Real.sqrt i.length from rfl,div_pow,
    Real.sq_sqrt i.length_pos.le]

end Critical.Shield.Alarm.Mass
