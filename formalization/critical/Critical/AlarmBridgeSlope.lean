import Critical.JointSlope

/-! A nondegenerate slope needs no asymptotic for the marked column.
The mean being small forces the column to have a fixed projection
onto the constant mode. Only the feedback of changing insertions
must then be estimated. -/
noncomputable section
namespace Critical.Trajectory.Chart.Response
open PAM4D FixedMass MeasureTheory Filter Readout Set
open scoped FixedMass InnerProductSpace Topology NNReal
local instance alarmBridgeSlopeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000

variable {Z : Type} [MeasurableSpace Z] {A : ℝ → Z → Hamiltonian}
  (h : Response A) (μ : Measure Z) [IsProbabilityMeasure μ]
  {c k l r S q R : ℝ} {F : ℝ → ℝ}

theorem projection (hk : 0 < k) (hc : k/2 ≤ ∫ z, h.value c z ∂μ) :
    1/4 ≤ (k⁻¹)^2*(∫ z, ‖h.u c z‖^2 ∂μ) := by
  have hi : Integrable (fun z => ‖h.u c z‖^2) μ := by
    refine (h.int_pair μ c c).congr (.of_forall fun z => ?_)
    rw [pair,(inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).trans (Complex.ofReal_pow _ _).symm,
      Complex.ofReal_re]
    rfl
  have he (z : Z) : k*h.value c z - (k/2)^2 ≤ ‖h.u c z‖^2 := by
    have hu : h.value c z ≤ ‖h.u c z‖ :=
      (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq (by rw [zeroMode_unit,one_mul]))
    nlinarith only [sq_nonneg (‖h.u c z‖-k/2),mul_le_mul_of_nonneg_left hu hk.le]
  have hv := (h.int_value μ c).const_mul k
  have hs := integral_mono (hv.sub (integrable_const ((k/2)^2))) hi he
  simp only [Pi.sub_apply] at hs
  rw [integral_sub hv (integrable_const _),integral_const_mul,integral_const,
    measureReal_univ_eq_one,one_smul] at hs
  rw [inv_pow,le_inv_mul_iff₀ (sq_pos_of_pos hk)]
  nlinarith only [hs,mul_le_mul_of_nonneg_left hc hk.le]

omit [IsProbabilityMeasure μ] in
theorem projected_mean (hk : 0 < k) (ht : k ≤ S) (hq : 0 < q)
    (hr : 2*R*q ≤ 1) (hc : |S/q*h.mean μ k c| ≤ R) :
    k/2 ≤ ∫ z, h.value c z ∂μ := by
  have hs := hk.trans_le ht
  have ha := (abs_le.mp hc).1
  have hu : -(R*q) ≤ k*h.mean μ k c := by
    rcases le_total 0 (h.mean μ k c) with hz|hz
    · have hR := (abs_nonneg _).trans hc
      exact (neg_nonpos.mpr (mul_nonneg hR hq.le)).trans (mul_nonneg hk.le hz)
    · rw [div_mul_eq_mul_div,le_div_iff₀ hq,neg_mul] at ha
      exact ha.trans (mul_le_mul_of_nonpos_right ht hz)
  have he : k*h.mean μ k c = ((∫ z, h.value c z ∂μ)-k) / k := by
    unfold mean
    field_simp
    ring
  rw [he,le_div_iff₀ hk] at hu
  nlinarith only [hu,mul_le_mul_of_nonneg_right hr hk.le]

def responsive (k c : ℝ) : Prop :=
  ∀ᶠ d : ℝ in 𝓝[≠] c, |(k⁻¹)^2*(∫ z, h.feedback c d z ∂μ)| ≤ 1/8*|d-c|

theorem on_segment (k : ℝ)
    (eq : ∀ c ∈ Icc l r, F c = S/q*h.mean μ k c) :
    ∃ K : ℝ≥0, LipschitzOnWith K F (Icc l r) := by
  obtain ⟨K,hK⟩ := h.lipschitz μ k
  refine ⟨‖S/q‖₊*K,LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [eq x hx,eq y hy,dist_eq_norm,← mul_sub,norm_mul,NNReal.coe_mul,
    coe_nnnorm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hK.dist_le_mul x y)
    (norm_nonneg _)

theorem negative (hk : 0 < k) (ht : k ≤ S) (hq : 0 < q) (hq' : q ≤ 1)
    (hr : 2*R*q ≤ 1) (eq : ∀ c ∈ Icc l r, F c = S/q*h.mean μ k c) :
    ∀ᵐ c : ℝ, c ∈ Ioo l r → |F c| < R → h.responsive μ k c → deriv F c ≤ -(S/8) := by
  obtain ⟨_,hl⟩ := h.lipschitz μ k
  filter_upwards [hl.ae_differentiableAt_real] with c hd hc hf hb
  have hh := h.derivative_bound μ hd.hasDerivAt hb
  rw [eq c (Ioo_subset_Icc_self hc)] at hf
  have hv := h.projection μ hk (h.projected_mean μ hk ht hq hr hf.le)
  have hu : deriv (h.mean μ k) c ≤ -(1/8) := by linarith only [hv,(abs_le.mp hh).1]
  have he : F =ᶠ[𝓝 c] fun x => S/q*h.mean μ k x :=
    (eventually_mem_set.mpr (Ioo_mem_nhds hc.1 hc.2)).mono
      fun x hx => eq x (Ioo_subset_Icc_self hx)
  rw [he.deriv_eq,(hd.hasDerivAt.const_mul (S/q)).deriv]
  have hs := hk.trans_le ht
  have hh' : S ≤ S/q := (le_div_iff₀ hq).mpr (mul_le_of_le_one_right hs.le hq')
  linarith only [mul_le_mul_of_nonneg_left hu (div_nonneg hs.le hq.le),hh']

end Critical.Trajectory.Chart.Response

