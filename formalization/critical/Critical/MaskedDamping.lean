import Critical.MaskedNuclear
import Critical.RealAxis

/-!
# Positive damping for masks with a common principal operator

The imaginary part of the domain equation bounds both resolvents, so
the second resolvent identity costs exactly two inverse damping factors.
-/
noncomputable section
namespace Critical.Modes.Sample
open PAM4D FixedMass Readout MeasureTheory TopologicalSpace
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type*} [MeasurableSpace Ω] (d e : Sample Ω)

def atDamping (σ : ℝ) : Ω → Operator := d.resolver.damped σ

theorem atDamping_one : d.atDamping 1 = d.damped := rfl

theorem atDamping_measurable (σ : ℝ) : Measurable (d.atDamping σ) :=
  d.resolver.damped_measurable σ

theorem atDamping_spec (σ : ℝ) (hσ : 0 < σ) (ω : Ω) :
    IsDomainInverse (RealAxis.damp (d.A ω) (Complex.I*(σ:ℂ))) (d.atDamping σ ω) :=
  d.resolver.damped_spec σ hσ ω (d.basis ω) (d.energy ω) (d.mem ω) (d.eig ω)

theorem atDamping_norm (σ : ℝ) (hσ : 0 < σ) (ω : Ω) :
    ‖d.atDamping σ ω‖ ≤ σ⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσ.le) fun f => ?_
  let u : UnitTorusDomain := ⟨d.atDamping σ ω f,(d.atDamping_spec σ hσ ω).inDomain f⟩
  have he : d.A ω u - (Complex.I*(σ:ℂ)) • (u:UnitTorusL2) = f :=
    (d.atDamping_spec σ hσ ω).apply_inverse f
  have hr : (⟪(u:UnitTorusL2),d.A ω u⟫_ℂ).im = 0 :=
    Complex.conj_eq_iff_im.1 ((inner_conj_symm (𝕜 := ℂ) (d.A ω u) (u:UnitTorusL2)).trans
      (d.symmetric ω u u))
  have hm : -(⟪(u:UnitTorusL2),f⟫_ℂ).im = σ * ‖(u:UnitTorusL2)‖^2 := by
    rw [← he,inner_sub_right,inner_smul_right,
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u:UnitTorusL2)).trans (Complex.ofReal_pow _ _).symm]
    simp [Complex.sub_im,Complex.mul_im,hr,← Complex.ofReal_pow]
  have hb := ((neg_le_abs _).trans (Complex.abs_im_le_norm _)).trans
    (norm_inner_le_norm (𝕜 := ℂ) (u:UnitTorusL2) f)
  rw [hm,sq,mul_left_comm σ] at hb
  change ‖(u:UnitTorusL2)‖ ≤ σ⁻¹ * ‖f‖
  rw [← div_eq_inv_mul,le_div_iff₀' hσ]
  by_cases hu : (u:UnitTorusL2) = 0
  · rw [hu,norm_zero,mul_zero]
    exact norm_nonneg _
  exact le_of_mul_le_mul_left hb (norm_pos_iff.mpr hu)

theorem atDamping_sub (σ : ℝ) (hσ : 0 < σ) (h : d.ref.D = e.ref.D) (ω : Ω) :
    d.atDamping σ ω - e.atDamping σ ω =
      d.atDamping σ ω * (e.V ω - d.V ω) * e.atDamping σ ω := by
  refine inverse_step (d.atDamping_spec σ hσ ω) (e.atDamping_spec σ hσ ω) ?_
  intro u
  simp only [RealAxis.damp,LinearMap.sub_apply,LinearMap.smul_apply,d.apply,e.apply,h,
    ContinuousLinearMap.sub_apply]
  abel

theorem atDamping_nuclear (σ : ℝ) (hσ : 0 < σ) (h : d.ref.D = e.ref.D) (ω : Ω)
    (hv : Nuclear (d.V ω - e.V ω)) :
    Nuclear (d.atDamping σ ω - e.atDamping σ ω) ∧
      nuc (d.atDamping σ ω - e.atDamping σ ω) ≤ σ⁻¹ * nuc (d.V ω - e.V ω) * σ⁻¹ := by
  have hs : Nuclear (e.V ω - d.V ω) := by simpa only [neg_sub] using hv.neg
  rw [d.atDamping_sub e σ hσ h ω]
  refine ⟨hs.sandwich _ _,(nuc_sandwich_le hs _ _).trans ?_⟩
  rw [nuc_sub_comm (e.V ω)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (d.atDamping_norm σ hσ ω) hv.nonneg)
    (e.atDamping_norm σ hσ ω) (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hσ.le) hv.nonneg)

theorem atDamping_sub_apply_measurable (σ : ℝ) (u : UnitTorusL2) :
    Measurable (fun ω => (d.atDamping σ ω - e.atDamping σ ω) u) := by
  letI : SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  exact ((d.atDamping_measurable σ).apply_continuousLinearMap u).sub
    ((e.atDamping_measurable σ).apply_continuousLinearMap u)

theorem atDamping_sub_measurable (σ : ℝ) (hσ : 0 < σ) (h : d.ref.D = e.ref.D)
    (hv : ∀ ω, Nuclear (d.V ω - e.V ω)) :
    Measurable (fun ω => d.atDamping σ ω - e.atDamping σ ω) :=
  measurable_of_nuclear_apply (d.atDamping_sub_apply_measurable e σ)
    (fun ω => (d.atDamping_nuclear e σ hσ h ω (hv ω)).1)

theorem atDamping_cost_measurable (σ : ℝ) :
    Measurable (fun ω => nuc (d.atDamping σ ω - e.atDamping σ ω)) :=
  measurable_nuc_of_apply (d.atDamping_sub_apply_measurable e σ)

theorem atDamping_cost_integrable {μ : Measure Ω} {B : Ω → ℝ} (σ : ℝ) (hσ : 0 < σ)
    (h : d.ref.D = e.ref.D) (hv : ∀ ω, Nuclear (d.V ω - e.V ω)) (hi : Integrable B μ)
    (hb : ∀ ω, nuc (d.V ω - e.V ω) ≤ B ω) :
    Integrable (fun ω => nuc (d.atDamping σ ω - e.atDamping σ ω)) μ := by
  apply ((hi.const_mul σ⁻¹).mul_const σ⁻¹).mono'
    (d.atDamping_cost_measurable e σ).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω => by
    obtain ⟨hn,hle⟩ := d.atDamping_nuclear e σ hσ h ω (hv ω)
    rw [Real.norm_of_nonneg hn.nonneg]
    exact hle.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hb ω) (inv_nonneg.mpr hσ.le)) (inv_nonneg.mpr hσ.le))

end Critical.Modes.Sample
