import Critical.PhysicalStay

/-! Second moments of the two correctors at a fixed Fourier wave.
No independence between the cutoff and the random corrector is used. -/
noncomputable section
namespace Critical.Stay
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y R : Ω → UnitTorusL2} {C D : ℝ}

structure Second (μ : Measure Ω) (X : Ω → UnitTorusL2) (C : ℝ) : Prop where
  integrable : Integrable (fun x => ‖X x‖^2) μ
  bound : (∫ x, ‖X x‖^2 ∂μ) ≤ C

theorem Second.combine {a b : ℝ} (hx : Second μ X C) (hy : Second μ Y D)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : Measurable R)
    (h : ∀ᵐ x ∂μ, ‖R x‖^2 ≤ a*‖X x‖^2+b*‖Y x‖^2) :
    Second μ R (a*C+b*D) := by
  have hh : Integrable (fun x => a*‖X x‖^2+b*‖Y x‖^2) μ :=
    (hx.integrable.const_mul _).add (hy.integrable.const_mul _)
  have hi : Integrable (fun x => ‖R x‖^2) μ := hh.mono' (hm.norm.pow_const 2).aestronglyMeasurable
    (h.mono fun x he => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact he)
  refine ⟨hi,(integral_mono_ae hi hh h).trans ?_⟩
  rw [integral_add (hx.integrable.const_mul _) (hy.integrable.const_mul _),
    integral_const_mul,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx.bound ha) (mul_le_mul_of_nonneg_left hy.bound hb)

theorem Second.displacement {K g : ℝ}
    (hx : Second μ X (K*g^(7/4:ℝ))) (hy : Second μ Y (K*g^(7/4:ℝ)))
    (hm : Measurable R) (h : ∀ᵐ x ∂μ, ‖R x‖^2 ≤ 2*‖X x‖^2+2*‖Y x‖^2) :
    Second μ R (4*K*g^(7/4:ℝ)) := by
  have ht := hx.combine hy (by norm_num) (by norm_num) hm h
  convert ht using 1
  ring

def errorCost (K : ℝ) := 6*K+12*K^3

/-- Exponents leave room for the logarithmic factors. The squared
middle coefficient contributes twice 29/16, the squared displacement
contributes 7/4, and the total exponent is 43/8. -/
theorem Second.residual {K g : ℝ} {T U : Ω → UnitTorusL2} (hg : 0 < g)
    (hx : Second μ X (K*g^(7/4:ℝ))) (hy : Second μ Y (K*g^(7/4:ℝ)))
    (ht : Second μ T (K*g^(43/8:ℝ))) (hu : Second μ U (K*g^(43/8:ℝ)))
    (hm : Measurable R)
    (h : ∀ᵐ x ∂μ, ‖R x‖^2 ≤ 3*‖T x‖^2 +
      6*(K*g^(29/16:ℝ))^2*(‖X x‖^2 + ‖Y x‖^2) + 3*‖U x‖^2) :
    Second μ R (errorCost K*g^(43/8:ℝ)) := by
  let L := 6*(K*g^(29/16:ℝ))^2
  have hv : 0 ≤ L := by unfold L; positivity
  have hm₁ : Integrable (fun x => ‖X x‖^2+‖Y x‖^2) μ := hx.integrable.add hy.integrable
  have hm₂ : Integrable (fun x => 3*‖T x‖^2+L*(‖X x‖^2+‖Y x‖^2)) μ :=
    (ht.integrable.const_mul _).add (hm₁.const_mul _)
  have hm₃ : Integrable (fun x => 3*‖T x‖^2+L*(‖X x‖^2+‖Y x‖^2)+3*‖U x‖^2) μ :=
    hm₂.add (hu.integrable.const_mul _)
  have hi : Integrable (fun x => ‖R x‖^2) μ := hm₃.mono' (hm.norm.pow_const 2).aestronglyMeasurable
    (h.mono fun x he => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact he)
  refine ⟨hi,(integral_mono_ae hi hm₃ h).trans ?_⟩
  rw [integral_add hm₂ (hu.integrable.const_mul _),
    integral_add (ht.integrable.const_mul _) (hm₁.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_add hx.integrable hy.integrable]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ht.bound (by norm_num : (0:ℝ) ≤ 3))
    (mul_le_mul_of_nonneg_left (add_le_add hx.bound hy.bound) hv))
      (mul_le_mul_of_nonneg_left hu.bound (by norm_num : (0:ℝ) ≤ 3))).trans_eq ?_
  have he : (g^(29/16:ℝ))^2*g^(7/4:ℝ) = g^(43/8:ℝ) := by
    rw [← Real.rpow_mul_natCast hg.le,← Real.rpow_add hg]
    norm_num
  unfold errorCost L
  linear_combination 12*K^3*he

end Critical.Stay
