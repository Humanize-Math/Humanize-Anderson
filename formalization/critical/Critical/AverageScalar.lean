import Critical.AveragePolar
import Critical.Poisson

/-! Scale back to the local length unit before applying the boundary
estimate. This retains the full squared radius in the critical bound. -/
noncomputable section
namespace Critical.LocalAverage
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {Ω : Type*} [MeasurableSpace Ω] (b : Sample Ω) (ω : Ω)
  (P : UnitTorusOperator) {g t σ n : ℝ}

def test (g t σ : ℝ) (x : ℝ) : UnitTorusOperator :=
  t⁻¹ • Q b ω P (g/t) σ x

theorem test_continuous (hg : 0 < g) (ht : 0 < t) (hs : 0 < σ) :
    Continuous (test b ω P g t σ) := by
  have hc : Continuous (fun x : ℝ => inverse b ω P (g/t) σ x) :=
    continuous_iff_continuousAt.mpr fun x =>
      (analytic b ω P _ (div_pos hg ht) hs (Complex.ofReal_im x).ge).continuousAt.comp
        Complex.continuous_ofReal.continuousAt
  exact continuous_const.smul ((continuous_const.mul hc).mul continuous_const)

theorem scalar_average (hg : 0 < g) (hg₁ : g ≤ 1) (ht : 0 < t) (hs : 0 < σ)
    (hp : ‖P‖ ≤ 1) (hn : 1 < n) (hb : t⁻¹*σ⁻¹ ≤ Real.exp (5*n)) :
    Average (test b ω P g t σ) (4*Real.pi*Real.exp 5*n/g) := by
  intro f hf
  let F (z : ℂ) := (t⁻¹:ℝ) * entry b ω P (g/t) σ f z
  have ha := div_pos hg ht
  have hF (z : ℂ) (hz : 0 ≤ z.im) : AnalyticAt ℂ F z :=
    analyticAt_const.mul (entry_analytic b ω P ha hs hz f)
  have he (z : ℂ) : ‖F z‖ = t⁻¹*‖entry b ω P (g/t) σ f z‖ := by
    unfold F
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  have he' (x : ℝ) : diag (test b ω P g t σ x) f = ‖F x‖ := by
    rw [diag,test,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right]
    rfl
  simp_rw [he']
  refine Poisson.first_moment_Icc (fun z hz => (hF z hz.le).differentiableAt)
    (fun z hz => (hF z hz).continuousAt.continuousWithinAt) ?_ hn hg ?_ hg₁ ?_
  · intro z hz
    unfold F
    rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact mul_nonneg (inv_nonneg.mpr ht.le) (positive b ω P ha hs hz f)
  · rw [he]
    exact (mul_le_mul_of_nonneg_left (center b ω P ha hs hf) (inv_nonneg.mpr ht.le)).trans_eq
      (by field_simp)
  · intro x _
    rw [he]
    exact (mul_le_mul_of_nonneg_left
      (entry_bound b ω P ha hs (Complex.ofReal_im x).ge hp hf) (inv_nonneg.mpr ht.le)).trans hb

end Critical.LocalAverage
