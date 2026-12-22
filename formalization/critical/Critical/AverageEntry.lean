import Critical.AverageAnalytic

/-! Herglotz property and unit-height bound for the compressed
resolvent of the physical displacement. No global dimension enters. -/
noncomputable section
namespace Critical.LocalAverage
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {Ω : Type*} [MeasurableSpace Ω] (b : Sample Ω) (ω : Ω)
  (P : UnitTorusOperator) (a σ : ℝ)

def Q (z : ℂ) := P * inverse b ω P a σ z * P.adjoint

def entry (f : UnitTorusL2) (z : ℂ) := ⟪f,Q b ω P a σ z f⟫_ℂ

theorem scalar (f : UnitTorusL2) (z : ℂ) :
    entry b ω P a σ f z =
      ⟪P.adjoint f,inverse b ω P a σ z (P.adjoint f)⟫_ℂ :=
  (ContinuousLinearMap.adjoint_inner_left P _ f).symm

variable {a σ}
  (ha : 0 < a) (hs : 0 < σ) {z : ℂ} (hz : 0 ≤ z.im)
include ha hs hz

theorem entry_analytic (f : UnitTorusL2) :
    AnalyticAt ℂ (entry b ω P a σ f) z := by
  let L := (innerSL ℂ (P.adjoint f)).comp
    (ContinuousLinearMap.apply ℂ UnitTorusL2 (P.adjoint f))
  rw [show entry b ω P a σ f = L ∘ (inverse b ω P a σ) from funext (scalar b ω P a σ f)]
  exact L.analyticAt _ |>.comp (analytic b ω P a ha hs hz)

theorem imaginary (f : UnitTorusL2) :
    z.im*a*‖Q b ω P a σ z f‖^2 ≤ (entry b ω P a σ f z).im := by
  rw [scalar,signal b ω P ha hs hz]
  exact le_add_of_nonneg_left (mul_nonneg hs.le (sq_nonneg _))

theorem positive (f : UnitTorusL2) : 0 ≤ (entry b ω P a σ f z).im :=
  le_trans (by positivity) (imaginary b ω P ha hs hz f)

theorem Q_norm (hp : ‖P‖ ≤ 1) : ‖Q b ω P a σ z‖ ≤ σ⁻¹ := by
  have hh : ‖P.adjoint‖ ≤ 1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hh).trans ?_)
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hp).trans
    (spec b ω P ha hs hz).2)

theorem entry_bound (hp : ‖P‖ ≤ 1) {f : UnitTorusL2} (hf : ‖f‖ ≤ 1) :
    ‖entry b ω P a σ f z‖ ≤ σ⁻¹ := by
  exact (norm_inner_le_norm f _).trans ((mul_le_of_le_one_left (norm_nonneg _) hf).trans
    (((Q b ω P a σ z).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hf).trans (Q_norm b ω P ha hs hz hp))))

omit hz in
theorem center {f : UnitTorusL2} (hf : ‖f‖ ≤ 1) :
    ‖entry b ω P a σ f Complex.I‖ ≤ 1/a := by
  let q := Q b ω P a σ Complex.I f
  have he : ‖entry b ω P a σ f Complex.I‖ ≤ ‖q‖ :=
    (norm_inner_le_norm f q).trans (mul_le_of_le_one_left (norm_nonneg _) hf)
  apply he.trans
  by_cases h : q = 0
  · rw [h,norm_zero]; positivity
  have hv := imaginary b ω P ha hs (by simp : 0 ≤ Complex.I.im) f
  rw [Complex.I_im,one_mul] at hv
  have hh : a*‖q‖^2 ≤ ‖q‖ := hv.trans ((Complex.im_le_norm _).trans he)
  apply (le_div_iff₀ ha).mpr
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  linarith only [hh]

end Critical.LocalAverage
