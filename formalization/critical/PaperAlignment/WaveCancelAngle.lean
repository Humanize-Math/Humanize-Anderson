import PaperAlignment.WaveCancelAngleIntegral

/-! Part II, angular term. Absolute and first derivative estimates are
uniform over all pairs of mollifiers, the whole closed segment, and all
symmetric matrices in the indicated open neighbourhood of identity. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate Matrix
set_option maxHeartbeats 850000
local notation "X" => Coordinates 4
variable (m n : UnitTorusMollifier) {t : ℝ} {Q : Entries} {f : X → ℝ} {B : ℝ}

theorem angular_symm (ht : t ∈ Icc (0:ℝ) 1) (Q : Entries) (i j : Fin 4) :
    angular m n ht Q i j = angular m n ht Q j i := by
  have he (x : X) : ratioEntry Q i j x = ratioEntry Q j i x := by rw [ratioEntry,ratioEntry,mul_comm (x i)]
  simp only [angular,Matrix.smul_apply,moment,Matrix.of_apply,he]

theorem angular_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : UnitTorusMollifier) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
      {Q : Entries} (_hQ : Q ∈ interior) (i j : Fin 4),
      DifferentiableAt ℝ (fun R => angular m n ht R i j) Q ∧
      |angular m n ht Q i j| ≤ C ∧
      ‖fderiv ℝ (fun R => angular m n ht R i j) Q‖ ≤ C := by
  obtain ⟨A,hA,h₁⟩ := angle_uniform areaWeight_smooth
  obtain ⟨B,hB,h₂⟩ := angle_uniform dualTable_smooth
  refine ⟨1 + A*8 + (A*(64*B)+8*A),by positivity,?_⟩
  intro m n t ht Q hQ i j
  let z (R : Entries) := moment R (direction m n t ht) i j
  have ha := ((areaWeight_smooth (angle_subset hQ)).differentiableAt (by simp)).hasFDerivAt
  have hz : DifferentiableAt ℝ z Q :=
    (moment_differential (direction_zero m n ht).1 hQ i j).differentiableAt
  have hd := ha.mul hz.hasFDerivAt
  have hb : ‖z Q‖ ≤ 8 := (Real.norm_eq_abs _).le.trans (angle_moment_bound m n hQ ht i j)
  have he : ‖fderiv ℝ z Q‖ ≤ 64*B := (moment_gradient_bound m n hQ ht i j).trans
    (mul_le_mul_of_nonneg_left (h₂ Q hQ).2 (by norm_num))
  change DifferentiableAt ℝ (fun R => areaWeight R*z R) Q ∧ |areaWeight Q*z Q| ≤ _ ∧
    ‖fderiv ℝ (fun R => areaWeight R*z R) Q‖ ≤ _
  refine ⟨hd.differentiableAt,?_,?_⟩
  · rw [← Real.norm_eq_abs,norm_mul]
    refine (mul_le_mul (h₁ Q hQ).1 hb (norm_nonneg _) hA).trans ?_
    exact le_trans (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_right (by positivity))
  rw [hd.fderiv]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_smul_le (areaWeight Q) (fderiv ℝ z Q)).trans (mul_le_mul (h₁ Q hQ).1 he (norm_nonneg _) hA))
    ((norm_smul_le (z Q) (fderiv ℝ areaWeight Q)).trans (mul_le_mul hb (h₁ Q hQ).2 (norm_nonneg _) (by norm_num)))).trans ?_)
  exact le_add_of_nonneg_left (by positivity)

theorem angular_lipschitz :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : UnitTorusMollifier) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
      {Q R : Entries} (_hQ : Q ∈ interior) (_hR : R ∈ interior) (i j : Fin 4),
      |angular m n ht Q i j - angular m n ht R i j| ≤ C * ‖Q-R‖ := by
  obtain ⟨C,hC,h⟩ := angular_uniform
  refine ⟨C,hC,?_⟩
  intro m n t ht Q R hQ hR i j
  rw [← Real.norm_eq_abs]
  exact (convex_ball origin (1/32)).norm_image_sub_le_of_norm_fderiv_le
    (fun s hs => (h m n ht hs i j).1) (fun s hs => (h m n ht hs i j).2.2) hR hQ

end Critical.TwoLoop.Return.FinitePart
end