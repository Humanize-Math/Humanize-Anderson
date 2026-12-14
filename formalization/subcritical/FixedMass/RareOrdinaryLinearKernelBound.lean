import FixedMass.RareOrdinaryGaussianProbe
import FixedMass.RareOrdinaryInverseLocalization
import FixedMass.NonlinearRareSupportMoments

/-! The limiting ordinary heat kernel has the linear weighted bound
when the weak inverse satisfies the Gaussian resolvent identity. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass InnerProductSpace Topology

noncomputable section
namespace FixedMass

theorem rare_ordinary_kernel_resolvent_identity
    (T : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (hSym : ∀ f g, ⟪f,T g⟫_ℝ = ⟪T f,g⟫_ℝ)
    (p q k l f g : EuclideanRealL2)
    (hp : T p = k+T f) (hq : T q = l+T g) :
    ⟪p,T q⟫_ℝ-⟪p,l⟫_ℝ = ⟪k,g⟫_ℝ+⟪f,T g⟫_ℝ := by
  rw [hq,inner_add_right,add_sub_cancel_left,hSym p g,hp,inner_add_left,← hSym f g]

private theorem ordinary_weighted_exp_le {γ d : ℝ} (hγ : 0 < γ) (hd : 0 ≤ d) :
    (1+d)^16*Real.exp (-γ*d) ≤ Real.exp γ*(16/γ)^16 := by
  have hl : 0 < 1+d := by positivity
  have h := exp_neg_mul_le_nat_ratio_pow (mul_pos hγ hl) (show (0:ℕ) < 16 by norm_num)
  norm_num only [Nat.cast_ofNat] at h
  have hEq : Real.exp (-γ*d) = Real.exp γ*Real.exp (-(γ*(1+d))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hEq,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (Real.exp_nonneg _)).trans_eq ?_
  congr 1
  rw [← mul_pow,show (1+d)*(16/(γ*(1+d))) = (16/γ) by field_simp [hl.ne',hγ.ne'] <;> ring]

set_option maxHeartbeats 1300000 in
theorem exists_weighted_rareOrdinaryLinearKernel_le
    {τ C γ a M : ℝ} (hτ : 0 < τ) (hC : 0 ≤ C) (hγ : 0 < γ) (hM : 0 ≤ M) :
    ∃ B > 0, ∀ (T : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
      (hSym : ∀ f g, ⟪f,T g⟫_ℝ = ⟪T f,g⟫_ℝ),
      (∀ (x y : Coordinates 4) (f g h k : EuclideanRealL2) {F G : ℝ}, 0 ≤ F → 0 ≤ G →
        (∀ᵐ z ∂(volume : Measure (Coordinates 4)), ‖f z‖ ≤ F*Real.exp (-a*dist z x)*‖h z‖) →
        (∀ᵐ z ∂(volume : Measure (Coordinates 4)), ‖g z‖ ≤ G*Real.exp (-a*dist z y)*‖k z‖) →
        |⟪f,T g⟫_ℝ| ≤ C*F*G*Real.exp (-γ*dist x y)*‖h‖*‖k‖) →
      ∀ (h : EuclideanRealL2), ‖h‖ ≤ M →
      ∀ (K P : Coordinates 4 → EuclideanRealL2),
      (∀ x, ⇑(K x) =ᵐ[volume] fun z ↦ euclideanHeat4 τ (x-z)) →
      (∀ x (f : EuclideanRealL2), (⇑f =ᵐ[volume] fun z ↦ euclideanHeat4 τ (x-z)*h z) →
        T (P x) = K x+T f) →
      ∀ x y, (1+dist x y)^16*|⟪P x,T (P y)⟫_ℝ-⟪P x,K y⟫_ℝ| ≤ B*‖h‖ := by
  let F := ((4*Real.pi*τ)^2)⁻¹*Real.exp (τ*a^2)
  let D := (4*Real.exp (2*τ*γ^2))*(((4*Real.pi*τ)^2)⁻¹*Real.exp (τ*γ^2))
  let A := D/(4*Real.pi*(2*τ))+C*F*F*M
  let W := Real.exp γ*(16/γ)^16
  let B := W*A+1
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hA : 0 ≤ A := by dsimp only [A,D,F]; positivity
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  refine ⟨B,by dsimp only [B]; positivity,?_⟩
  intro T hSym hWeight h hh K P hK hP x y
  obtain ⟨f,hf,hF'⟩ := exists_euclideanHeat4_mul_L2 (a := a) hτ x h
  obtain ⟨g,hg,hG'⟩ := exists_euclideanHeat4_mul_L2 (a := a) hτ y h
  rw [rare_ordinary_kernel_resolvent_identity T hSym (P x) (P y) (K x) (K y) f g (hP x f hf) (hP y g hg)]
  have hQuad := hWeight x y f g h h hF hF hF' hG'
  have hLin' : ⟪K x,g⟫_ℝ = ∫ z, euclideanHeat4 τ (x-z)*h z*euclideanHeat4 τ (y-z) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hK x,hg] with z hKz hg'
    rw [hKz,hg']
    change (euclideanHeat4 τ (y-z)*h z)*euclideanHeat4 τ (x-z) =
      euclideanHeat4 τ (x-z)*h z*euclideanHeat4 τ (y-z)
    ring
  have hLin : |⟪K x,g⟫_ℝ| ≤ (D/(4*Real.pi*(2*τ)))*Real.exp (-γ*dist x y)*‖h‖ := by
    rw [hLin']
    exact abs_integral_euclideanHeat4_potential_pair_le (γ := γ) hτ x y h
  have hQuad' : |⟪f,T g⟫_ℝ| ≤ (C*F*F*M)*Real.exp (-γ*dist x y)*‖h‖ := by
    refine (hQuad.trans (mul_le_mul_of_nonneg_left hh (by positivity))).trans_eq ?_
    ac_rfl
  have hEstimate := (abs_add _ _).trans ((add_le_add hLin hQuad').trans_eq
    (show (D/(4*Real.pi*(2*τ)))*Real.exp (-γ*dist x y)*‖h‖+(C*F*F*M)*Real.exp (-γ*dist x y)*‖h‖ =
      A*Real.exp (-γ*dist x y)*‖h‖ by dsimp only [A]; ring))
  calc
    _ ≤ (1+dist x y)^16*(A*Real.exp (-γ*dist x y)*‖h‖) :=
      mul_le_mul_of_nonneg_left hEstimate (by positivity)
    _ = ((1+dist x y)^16*Real.exp (-γ*dist x y))*(A*‖h‖) := by ac_rfl
    _ ≤ W*(A*‖h‖) := mul_le_mul_of_nonneg_right (ordinary_weighted_exp_le hγ dist_nonneg) (by positivity)
    _ ≤ _ := by dsimp only [B]; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

end FixedMass
