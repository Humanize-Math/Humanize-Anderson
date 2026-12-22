import Critical.StayModes

/-! The bounded scalar score on the upper closed half-plane.
A deterministic error in one matrix element can be integrated without
a moment estimate on the unmodified inverse. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

private theorem pole_bound {z : ℂ} (hz : 0 ≤ z.im) :
    1 - Complex.I*z ≠ 0 ∧ ‖(1 - Complex.I*z)⁻¹‖ ≤ 1 := by
  have hh : 1 ≤ (1 - Complex.I*z).re := by simp [hz]
  have hn := hh.trans (Complex.re_le_norm _)
  exact ⟨norm_pos_iff.mp (zero_lt_one.trans_le hn),by rw [norm_inv]; exact inv_le_one_of_one_le₀ hn⟩

theorem score_lip {x y : ℂ} (hx : 0 ≤ x.im) (hy : 0 ≤ y.im) :
    |H x - H y| ≤ ‖x-y‖ := by
  let a := 1 - Complex.I*x
  let b := 1 - Complex.I*y
  obtain ⟨ha,hA⟩ := pole_bound hx
  obtain ⟨hb,hB⟩ := pole_bound hy
  have he : a⁻¹ - b⁻¹ = a⁻¹*(b-a)*b⁻¹ := by
    unfold a b
    field_simp
  change |(a⁻¹).re - (b⁻¹).re| ≤ _
  rw [← Complex.sub_re,he,norm_sub_rev x y]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,show b-a = Complex.I*(x-y) by unfold a b; ring,
    norm_mul,Complex.norm_I,one_mul,norm_sub_rev y x]
  exact (mul_le_of_le_one_right (by positivity) hB).trans
    (mul_le_of_le_one_left (norm_nonneg _) hA)

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {F G : Ω → ℂ} {B : ℝ}

theorem score_integral (hf : AEMeasurable F (Q : Measure Ω))
    (hg : AEMeasurable G (Q : Measure Ω))
    (hp : ∀ᵐ x ∂(Q : Measure Ω), 0 ≤ (F x).im)
    (hq : ∀ᵐ x ∂(Q : Measure Ω), 0 ≤ (G x).im)
    (he : ∀ᵐ x ∂(Q : Measure Ω), ‖F x-G x‖ ≤ B) :
    |M Q F - M Q G| ≤ B := by
  have hi := H_integrable Q hf hp
  have hj := H_integrable Q hg hq
  rw [M,M,← integral_sub hi hj,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const B) ?_).trans_eq ?_
  · filter_upwards [hp,hq,he] with x hx hy hh
    rw [Real.norm_eq_abs]
    exact (score_lip hx hy).trans hh
  · rw [integral_const,measureReal_univ_eq_one,one_smul]

theorem contact_nonneg (d : Modes.Sample Ω) {η : ℝ} (hη : 0 < η) (f : UnitTorusL2)
    (x : Ω) : 0 ≤ (contactEntry d η f x).im := by
  have he := resolvent_im (f := f) (X := d.atDamping η x f) (d.basis x)
    (fun j => (1:ℝ)*d.energy x j) zero_lt_one (fun j => solutionMode d 1 x j hη f)
  exact (mul_nonneg hη.le (sq_nonneg _)).trans_eq he.symm

end Critical.Trajectory.FirstContact
