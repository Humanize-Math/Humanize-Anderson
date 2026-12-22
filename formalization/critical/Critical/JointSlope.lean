import Critical.JointResponse

/-! The derivative of the mass measurement follows from the response
norm and a bound on the scalar feedback from the varying masks. No
pointwise differentiability of any masking decision is needed. -/
noncomputable section
namespace Critical.Trajectory.Chart.Response
open PAM4D FixedMass MeasureTheory Filter Readout Set
open scoped FixedMass InnerProductSpace Topology Interval
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Z : Type} [MeasurableSpace Z] {A : ℝ → Z → Hamiltonian}
  (h : Response A) (μ : Measure Z) [IsProbabilityMeasure μ]

theorem quotient (k c d : ℝ) (hd : d ≠ c) :
    -slope (h.mean μ k) c d - (k⁻¹)^2*(∫ z, h.pair c d z ∂μ) =
      (k⁻¹)^2 * (∫ z, h.feedback c d z ∂μ) / (d-c) := by
  rw [h.feedback_mean,slope_def_field,mean,mean]
  have he := sub_ne_zero.mpr hd
  rw [eq_div_iff he,sub_mul,neg_mul,div_mul_cancel₀ _ he]
  ring

theorem derivative_bound {k c e v : ℝ}
    (hd : HasDerivAt (h.mean μ k) v c)
    (hf : ∀ᶠ d : ℝ in 𝓝[≠] c, |(k⁻¹)^2*(∫ z, h.feedback c d z ∂μ)| ≤ e*|d-c|) :
    |-v - (k⁻¹)^2*(∫ z, ‖h.u c z‖^2 ∂μ)| ≤ e := by
  have hp := ((h.pair_continuous μ c).tendsto c).mono_left
    (nhdsWithin_le_nhds (s := {c}ᶜ))
  have hs := ((hasDerivAt_iff_tendsto_slope.mp hd).neg.sub (hp.const_mul ((k⁻¹)^2))).abs
  have he (z : Z) : h.pair c c z = ‖h.u c z‖^2 := by
    rw [pair,(inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).trans (Complex.ofReal_pow _ _).symm,
      Complex.ofReal_re]
    rfl
  simp_rw [← he]
  apply le_of_tendsto hs
  filter_upwards [hf,self_mem_nhdsWithin] with d hd hne
  change d ≠ c at hne
  rw [h.quotient μ k c d hne,abs_div]
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr hd

def Mark (k r L α x y : ℝ) : Prop :=
  let j := (L/r)^(1/4:ℝ)
  ∀ᵐ c : ℝ, c ∈ uIcc x y →
    |(k⁻¹)^2 * (∫ z, ‖h.u c z‖^2 ∂μ) - j| ≤ α*j/2 ∧
    ∀ᶠ d : ℝ in 𝓝[≠] c, |(k⁻¹)^2*(∫ z, h.feedback c d z ∂μ)| ≤ α*j/2*|d-c|

theorem slope {k r L α x y : ℝ} (hm : h.Mark μ k r L α x y) :
    MassSlope (h.mean μ k) r L α x y := by
  obtain ⟨K,hK⟩ := h.lipschitz μ k
  have hd : ∀ᵐ c : ℝ, HasDerivAt (h.mean μ k) (deriv (h.mean μ k) c) c :=
    hK.ae_differentiableAt_real.mono fun _ hc => hc.hasDerivAt
  refine ⟨⟨K,hK⟩,deriv (h.mean μ k),hd,?_⟩
  filter_upwards [hd,hm] with c hc ht
  intro hi
  obtain ⟨ha,hb⟩ := ht hi
  exact (abs_sub_le _ _ _).trans ((add_le_add (h.derivative_bound μ hc hb) ha).trans_eq
    (by ring))

end Critical.Trajectory.Chart.Response
