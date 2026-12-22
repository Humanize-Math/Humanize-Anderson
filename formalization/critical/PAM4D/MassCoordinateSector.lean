import PAM4D.Mass
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Geometry and regularity of the parabolic mass coordinate
-/

open Filter Metric Set
open scoped NNReal Topology

noncomputable section
namespace PAM4D

def massSlit : Set ℂ := {w : ℂ | w.re ≤ 0 ∧ w.im = 0}

/-- Every fixed-point ball stays uniformly clear of the negative real
slit, for the full right Laplace half-plane. -/
theorem parabolicMassBall_in_slitSector {η : ℝ≥0} (hη : (η : ℝ) ≤ 1 / 16) {z m : ℂ}
    (hz : 0 ≤ z.re) (hm : m ∈ closedBall (1 + z) (2 * (η : ℝ) * ‖z‖)) :
    7 / 8 ≤ ‖m‖ ∧ (7 / 9) * ‖m‖ ≤ infDist m massSlit := by
  let a := 1 + z
  have ha (x : ℝ) (hx : 0 ≤ x) : ‖a‖ ≤ ‖a + (x : ℂ)‖ := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
    simp only [Complex.sq_norm, Complex.normSq_apply, a, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, zero_add, add_zero]
    nlinarith [mul_nonneg (show 0 ≤ 1 + z.re by linarith) hx, sq_nonneg x]
  have haz : ‖z‖ ≤ ‖a‖ := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
    simp only [Complex.sq_norm, Complex.normSq_apply, a, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, zero_add]
    nlinarith
  have ha₁ : 1 ≤ ‖a‖ := by
    refine le_trans ?_ (Complex.re_le_norm a)
    simp only [a, Complex.add_re, Complex.one_re, le_add_iff_nonneg_right, hz]
  have hmA : ‖m - a‖ ≤ (1 / 8) * ‖a‖ := by
    rw [mem_closedBall, dist_eq_norm] at hm
    exact hm.trans (mul_le_mul (by linarith) haz (norm_nonneg _) (by positivity))
  have hUpper : ‖m‖ ≤ (9 / 8) * ‖a‖ := by
    have h := norm_add_le (m - a) a
    rw [sub_add_cancel] at h
    linarith
  have hLower : (7 / 8) * ‖a‖ ≤ ‖m‖ := by
    have h := norm_sub_le m (m - a)
    rw [sub_sub_cancel] at h
    linarith
  refine ⟨by linarith, ?_⟩
  apply (le_infDist (show massSlit.Nonempty from ⟨0, by simp [massSlit]⟩)).mpr
  intro w hw
  have hwEq : w = (w.re : ℂ) := Complex.ext (by simp) (by simpa using hw.2)
  have h₀ : ‖a‖ ≤ ‖a - w‖ := by
    rw [hwEq, sub_eq_add_neg, ← Complex.ofReal_neg]
    exact ha (-w.re) (neg_nonneg.mpr hw.1)
  have h := norm_add_le (a - m) (m - w)
  rw [sub_add_sub_cancel, norm_sub_rev a m] at h
  rw [dist_eq_norm]
  linarith

private def massCoordinateIter (C : ℂ → ℂ) (z : ℂ) : ℕ → ℂ
  | 0 => 1 + z
  | n + 1 => 1 + z + (C 1 - C (massCoordinateIter C z n))

/-- The uniquely normalized mass is holomorphic where the moving
contraction balls stay in the holomorphic region of the counterterm.
The same estimate proves continuity on closed parameter subsets. -/
theorem massCoordinate_exists_holomorphic (C : ℂ → ℂ) (η : ℝ≥0)
    (hη : (η : ℝ) < 1 / 2) {s D : Set ℂ} (hD : IsOpen D) (hC : DifferentiableOn ℂ C D)
    (hEntry : ∀ z ∈ s, ‖C 1 - C (1 + z)‖ ≤ (η : ℝ) * ‖z‖)
    (hBall : ∀ z ∈ s, closedBall (1 + z) (2 * (η : ℝ) * ‖z‖) ⊆ D)
    (hJet : ∀ z ∈ s, ∀ m ∈ closedBall (1 + z) (2 * (η : ℝ) * ‖z‖), ‖deriv C m‖ ≤ (η : ℝ)) :
    ∃ μ : ℂ → ℂ, ContinuousOn μ s ∧ DifferentiableOn ℂ μ (interior s) ∧
      ∀ z ∈ s, μ z ∈ closedBall (1 + z) (2 * (η : ℝ) * ‖z‖) ∧
        μ z + C (μ z) = 1 + z + C 1 := by
  classical
  let B (z : ℂ) := closedBall (1 + z) (2 * (η : ℝ) * ‖z‖)
  have hd (z : ℂ) (hz : z ∈ s) (m : ℂ) (hm : m ∈ B z) : DifferentiableAt ℂ C m :=
    (hC m (hBall z hz hm)).differentiableAt (hD.mem_nhds (hBall z hz hm))
  have he (z : ℂ) (hz : z ∈ s) := massCoordinate_existsUnique C z η hη (hEntry z hz) (hd z hz) (hJet z hz)
  let μ (z : ℂ) : ℂ := if hz : z ∈ s then (he z hz).exists.choose else 1 + z
  have hμ (z : ℂ) (hz : z ∈ s) : μ z ∈ B z ∧ μ z + C (μ z) = 1 + z + C 1 := by
    simpa only [μ, dif_pos hz] using (he z hz).exists.choose_spec
  have hLip (z : ℂ) (hz : z ∈ s) (a b : ℂ) (ha : a ∈ B z) (hb : b ∈ B z) :
      ‖C a - C b‖ ≤ (η : ℝ) * ‖a - b‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (hd z hz) (hJet z hz) (convex_closedBall _ _) hb ha
  have hIter (n : ℕ) (z : ℂ) (hz : z ∈ s) : massCoordinateIter C z n ∈ B z := by
    induction n with
    | zero => exact mem_closedBall_self (by positivity)
    | succ n ih =>
      have hCenter : 1 + z ∈ B z := mem_closedBall_self (by positivity)
      have hShort : ‖(1 + z) - massCoordinateIter C z n‖ ≤ 2 * (η : ℝ) * ‖z‖ := by
        simpa only [B, mem_closedBall, dist_eq_norm, norm_sub_rev] using ih
      dsimp only [B]
      rw [mem_closedBall, dist_eq_norm]
      change ‖1 + z + (C 1 - C (massCoordinateIter C z n)) - (1 + z)‖ ≤ _
      rw [add_sub_cancel_left, show C 1 - C (massCoordinateIter C z n) =
        (C 1 - C (1 + z)) + (C (1 + z) - C (massCoordinateIter C z n)) by ring]
      refine (norm_add_le _ _).trans ((add_le_add (hEntry z hz) (hLip z hz _ _ hCenter ih)).trans ?_)
      have hη₀ : 0 ≤ (η : ℝ) * ‖z‖ := by positivity
      calc
        _ ≤ (η : ℝ) * ‖z‖ + (η : ℝ) * (2 * (η : ℝ) * ‖z‖) :=
          add_le_add_left (mul_le_mul_of_nonneg_left hShort η.2) _
        _ = (1 + 2 * (η : ℝ)) * ((η : ℝ) * ‖z‖) := by ring
        _ ≤ 2 * (η : ℝ) * ‖z‖ := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
            (show 1 + 2 * (η : ℝ) ≤ 2 by linarith) hη₀
  have hRate (n : ℕ) (z : ℂ) (hz : z ∈ s) :
      dist (massCoordinateIter C z n) (μ z) ≤ (η : ℝ) ^ n * (2 * (η : ℝ) * ‖z‖) := by
    induction n with
    | zero => simpa only [massCoordinateIter, dist_comm (1 + z), pow_zero, one_mul] using (hμ z hz).1
    | succ n ih =>
      have hFix : μ z = 1 + z + (C 1 - C (μ z)) := by linear_combination (hμ z hz).2
      have h₁ := hLip z hz (μ z) (massCoordinateIter C z n) (hμ z hz).1 (hIter n z hz)
      rw [dist_eq_norm, norm_sub_rev] at ih
      rw [pow_succ, mul_assoc]
      change dist (1 + z + (C 1 - C (massCoordinateIter C z n))) (μ z) ≤ _
      have hDist : dist (1 + z + (C 1 - C (massCoordinateIter C z n))) (μ z) =
          ‖C (μ z) - C (massCoordinateIter C z n)‖ := by
        conv_lhs => rw [dist_eq_norm]; arg 1; arg 2; rw [hFix]
        congr 1
        ring
      rw [hDist]
      calc
        _ ≤ (η : ℝ) * ‖μ z - massCoordinateIter C z n‖ := h₁
        _ ≤ (η : ℝ) * ((η : ℝ) ^ n * (2 * (η : ℝ) * ‖z‖)) := mul_le_mul_of_nonneg_left ih η.2
        _ = _ := by ring
  let f (n : ℕ) (z : ℂ) := massCoordinateIter C z n
  have hConv : TendstoLocallyUniformlyOn f μ atTop s := by
    apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro ε hε z hz
    let b := 2 * (η : ℝ) * (‖z‖ + 1)
    have hT : Tendsto (fun n : ℕ ↦ (η : ℝ) ^ n * b) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one η.2 (hη.trans (by norm_num))).mul_const b
    refine ⟨s ∩ ball z 1, inter_mem_nhdsWithin s (ball_mem_nhds z one_pos), ?_⟩
    filter_upwards [hT.eventually_lt_const hε] with n hn w hw
    have hNormW : ‖w‖ ≤ ‖z‖ + 1 := by
      have hTri := norm_sub_le w z
      have hNear : ‖w - z‖ < 1 := by simpa only [dist_eq_norm, mem_ball] using hw.2
      have hSum := norm_add_le (w - z) z
      rw [sub_add_cancel] at hSum
      linarith
    rw [dist_comm]
    exact (hRate n w hw.1).trans_lt ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hNormW (by positivity)) (by positivity)).trans_lt hn)
  have hCont (n : ℕ) : ContinuousOn (f n) s := by
    induction n with
    | zero => exact (continuous_const.add continuous_id).continuousOn
    | succ n ih =>
      exact (continuous_const.add continuous_id).continuousOn.add
        (continuousOn_const.sub (hC.continuousOn.comp ih fun z hz ↦ hBall z hz (hIter n z hz)))
  have hDiff (n : ℕ) : DifferentiableOn ℂ (f n) (interior s) := by
    induction n with
    | zero => exact (differentiable_const _).differentiableOn.add differentiable_id.differentiableOn
    | succ n ih =>
      exact ((differentiable_const _).differentiableOn.add differentiable_id.differentiableOn).add
        ((differentiableOn_const _).sub (hC.comp ih fun z hz ↦
          hBall z (interior_subset hz) (hIter n z (interior_subset hz))))
  exact ⟨μ, hConv.continuousOn (.of_forall hCont),
    (hConv.mono interior_subset).differentiableOn (.of_forall hDiff) isOpen_interior, hμ⟩

end PAM4D
