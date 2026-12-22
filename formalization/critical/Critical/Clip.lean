import Critical.Physical
import FixedMass.PhysicalTruncation

/-!
# Terminal clipping in the actual critical window

The Gaussian supremum estimate of the fixed-mass development is stated
for one fixed strength.  The tuning relation bounds every moving strength
by 2π eventually.  The clipping threshold at this fixed strength is
absorbed by the terminal cutoff uniformly in the last dyadic scale.
-/

noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass

namespace Critical
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem fixed_strength_bound {u : ℝ} :
    ∀ᶠ i in Cutoff.approach u, i.strength ≤ 2 * Real.pi := by
  have he : Tendsto (Cutoff.error u) (Cutoff.approach u) (𝓝 0) :=
    (Cutoff.tendsto_iff.mp
      (show Tendsto id (Cutoff.approach u) (Cutoff.approach u) from tendsto_id)).2
  filter_upwards [he.eventually (le_mem_nhds (show (-1 : ℝ) < 0 by norm_num)),
    Cutoff.length_tendsto.eventually (eventually_ge_atTop 1),
    Cutoff.length_tendsto.eventually (eventually_ge_atTop (2*(1-u)))] with i hi h₁ h₂
  have hy : i.length / 2 ≤ i.y := by
    change -1 ≤ Cutoff.error u i at hi
    unfold Cutoff.error at hi
    linarith [Real.log_nonneg h₁]
  unfold Cutoff.y at hy
  have hs := (le_div_iff₀ (pow_pos i.coupling_pos 2)).mp hy
  apply (sq_le_sq₀ i.coupling_pos.le (by positivity : 0 ≤ 2 * Real.pi)).mp
  apply le_of_mul_le_mul_left _ i.length_pos
  linarith

private theorem clip_threshold (i : Cutoff) {B N : ℝ} (hB : 2*B ≤ Real.exp i.length)
    (hN : i.length < 2*N) : B / i.ε^2 ≤ Real.exp (6*N)/2 := by
  have he : Real.exp i.length = 1 / i.ε :=
    Real.exp_log (one_div_pos.mpr i.positive)
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc
    _ = 2*B * Real.exp i.length ^ 2 := by rw [he, div_pow, one_pow]; ring
    _ ≤ Real.exp i.length * Real.exp i.length ^ 2 :=
      mul_le_mul_of_nonneg_right hB (sq_nonneg _)
    _ ≤ Real.exp (6*N) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem norm_le_of_unclipped (i : Cutoff) (ω : Ω) {B : ℝ} (hB : 0 < B)
    (hs : i.strength ≤ 2 * Real.pi)
    (h : clampedPotential B (2 * Real.pi) i.ε (φ.sample W i.ε ω) =
      rawPotential (2 * Real.pi) i.ε (φ.sample W i.ε ω)) :
    ‖torusScaledNoiseOperator (coupling i.strength i.ε : ℂ) (φ.sample W i.ε ω)‖ ≤
      B / i.ε ^ 2 := by
  rw [torusScaledNoiseOperator, ← map_smul, torusMultiplicationCLM_apply]
  refine (torusMultiplication_norm_le _).trans ((ContinuousMap.norm_le _
    (show 0 ≤ B / i.ε ^ 2 by positivity)).mpr fun z => ?_)
  have hg : 0 < coupling i.strength i.ε := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have hg' : coupling i.strength i.ε ≤ coupling (2 * Real.pi) i.ε :=
    div_le_div_of_nonneg_right hs (Real.sqrt_nonneg _)
  have hr : φ.sample W i.ε ω z = ((φ.sample W i.ε ω z).re : ℂ) :=
    Complex.ext rfl (φ.sample_real W i.ε ω z)
  have hb := (clampedPotential_eq_iff hB.le _).mp h z
  rw [abs_mul, abs_of_nonneg (hg.le.trans hg')] at hb
  rw [ContinuousMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hg.le,
    hr, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right hg' (abs_nonneg _)).trans hb

/-- The probability is exponentially small at any prescribed rate,
uniformly over the terminal scales in the critical window. -/
theorem physical_clip_rate {u A : ℝ} (hA : 0 < A) :
    ∀ᶠ i in Cutoff.approach u, ∀ N : ℝ, N ≤ i.length → i.length < 2*N →
      (P : Measure Ω).real {ω | Real.exp (6*N)/2 <
        ‖torusScaledNoiseOperator (coupling i.strength i.ε : ℂ) (φ.sample W i.ε ω)‖} ≤
          Real.exp (-A * N) := by
  obtain ⟨B,hB,ht⟩ := φ.truncation_error W (show 0 < 2 * Real.pi by positivity) hA
  have he : Tendsto Cutoff.ε (Cutoff.approach u) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(Cutoff.tendsto_iff.mp
      (show Tendsto id (Cutoff.approach u) (Cutoff.approach u) from tendsto_id)).1,
        Eventually.of_forall Cutoff.positive⟩
  filter_upwards [fixed_strength_bound, he.eventually ht,
    (Real.tendsto_exp_atTop.comp Cutoff.length_tendsto).eventually
      (eventually_ge_atTop (2*B))] with i hs hi hbig
  intro N hN hN'
  have hsub : {ω | Real.exp (6*N)/2 <
      ‖torusScaledNoiseOperator (coupling i.strength i.ε : ℂ) (φ.sample W i.ε ω)‖} ⊆
      {ω | clampedPotential B (2 * Real.pi) i.ε (φ.sample W i.ε ω) ≠
        rawPotential (2 * Real.pi) i.ε (φ.sample W i.ε ω)} := by
    intro ω hω h
    exact (not_le_of_gt hω) ((norm_le_of_unclipped φ W i ω hB hs h).trans
      (clip_threshold i hbig hN'))
  exact (ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _)
    ((measure_mono hsub).trans hi)).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hN (neg_nonpos.mpr hA.le)))

theorem physical_clip {u : ℝ} :
    ∀ᶠ i in Cutoff.approach u, ∀ N : ℝ, N ≤ i.length → i.length < 2*N →
      (P : Measure Ω).real {ω | Real.exp (6*N)/2 <
        ‖torusScaledNoiseOperator (coupling i.strength i.ε : ℂ) (φ.sample W i.ε ω)‖} ≤
          Real.exp (-N) := by
  simpa only [neg_one_mul] using physical_clip_rate φ W (u := u) zero_lt_one

end Critical
