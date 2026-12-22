import PaperAlignment.CommonPrescribedSecant

noncomputable section
namespace Critical.Shield.Prescribed.Exposure
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedRmsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]

private theorem three_sq (a b c : ℝ) :
    (a + b + |c|)^2 ≤ 3*(a^2 + b^2 + c^2) := by
  nlinarith only [sq_nonneg (a-b),sq_nonneg (b-|c|),sq_nonneg (a-|c|),sq_abs c]

theorem cost_rms (s δ σ B : ℝ) (v : Trajectory.Body) (f : UnitTorusL2)
    {M X : Z → ℝ} (hM : MemLp M 2 μ) (hi : Integrable X μ)
    (hj : Integrable (fun z => X z ^ 2) μ) {K Q : ℝ}
    (hX : (∫ z, X z ^ 2 ∂μ) ≤ K)
    (hQ : 3 * (cost s δ σ B v f 0 ^ 2 +
      (Scalar.price (time s) σ f * (time s/δ)^2)^2 * (∫ z, M z ^ 2 ∂μ) + K) ≤ Q) :
    let F z := cost s δ σ B v f (M z) + |X z|
    Integrable (fun z => F z ^ 2) μ ∧ (∫ z, F z ^ 2 ∂μ) ≤ Q := by
  intro F
  let a := cost s δ σ B v f 0
  let b := Scalar.price (time s) σ f * (time s/δ)^2
  have he (z) : F z = a + b*M z + |X z| := by
    unfold F a b cost
    ring
  have hm : Integrable (fun z => M z ^ 2) μ :=
    (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mp hM
  have hf : Integrable F μ := by
    rw [show F = (fun z => a + b*M z + |X z|) from funext he]
    exact ((integrable_const a).add ((hM.integrable (by norm_num)).const_mul b)).add hi.abs
  let G z := 3 * (a^2 + b^2 * M z ^ 2 + X z ^ 2)
  have hg : Integrable G μ :=
    (((integrable_const _).add (hm.const_mul _)).add hj).const_mul _
  have hu : ∀ z, F z ^ 2 ≤ G z := by
    intro z
    unfold G
    rw [he,← mul_pow]
    exact three_sq a (b*M z) (X z)
  have hn := hg.mono' (hf.aestronglyMeasurable.pow 2) (.of_forall fun z => by
    change ‖F z ^ 2‖ ≤ G z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hu z)
  refine ⟨hn,(integral_mono hn hg hu).trans ?_⟩
  have hJ : Integrable (fun z => a^2 + b^2 * M z ^ 2) μ := (integrable_const _).add (hm.const_mul _)
  unfold G
  rw [integral_const_mul,integral_add hJ hj,
    integral_add (integrable_const _) (hm.const_mul _),integral_const,measureReal_univ_eq_one,
    one_smul,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hX) (by norm_num : (0:ℝ) ≤ 3)).trans hQ

#print axioms cost_rms
end Critical.Shield.Prescribed.Exposure
