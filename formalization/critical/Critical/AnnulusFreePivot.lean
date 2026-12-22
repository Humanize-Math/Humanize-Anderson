import Critical.AnnulusFreeMajor

/-! Removing both earlier heat kernels from the later columns. The
ordinary field appears on the later side, so its defect does not
contain a norm of the tangent or an individual screening increment. -/
noncomputable section
namespace Critical.Tangent.GreenSum
open MeasureTheory
open scoped ENNReal InnerProductSpace
set_option maxHeartbeats 320000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (H D G K W : E →L[ℂ] E) (x : E)

def pre (H D G : E →L[ℂ] E) (x : E) := x - D (H (G (H x)))

def branch (H K W : E →L[ℂ] E) (x : E) := H (W (H (K x)))

theorem pre_image (Z : E →L[ℂ] E) (hz : ∀ u, H (D (H u)) = Z u) :
    H (pre H D G x) = H x - Z (G (H x)) := by
  rw [pre,map_sub,hz]

theorem pre_sub (hk : ∀ u, H (K u) = K (H u)) (hg : G-K = K*W*K) :
    pre H D G x - pre H D K x = - D (K (branch H K W x)) := by
  have he : G (H x) - K (H x) = K (W (K (H x))) := DFunLike.congr_fun hg _
  rw [pre,pre,sub_sub_sub_cancel_left,← map_sub,← map_sub,← neg_sub,he,map_neg,map_neg,
    hk,branch,hk x]
  
theorem pre_error {s t : ℝ} (ht : 0 < t) (hd : ‖D‖ ≤ 4/t)
    (hs : ‖K‖ ≤ s) (hk : ∀ u, H (K u) = K (H u)) (hg : G-K = K*W*K) :
    ‖pre H D G x - pre H D K x‖ ≤ 4*(s/t)*‖branch H K W x‖ := by
  rw [pre_sub H D G K W x hk hg,norm_neg]
  refine (D.le_opNorm _).trans ((mul_le_mul hd ((K.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hs (norm_nonneg _))) (norm_nonneg _) (by positivity)).trans_eq ?_)
  ring

theorem pulse_norm {s β c : ℝ} (hs : 0 < s) (hb : 0 < β)
    (hh : ‖H x‖ ≤ c/s) (hg : ‖G‖ ≤ s/β) : ‖G (H x)‖ ≤ c/β :=
  (G.le_opNorm _).trans ((mul_le_mul hg hh (norm_nonneg _) (by positivity)).trans_eq
    (by field_simp; ring))

theorem branch_bound {s t β c : ℝ} (hs : 0 < s) (ht : 0 < t) (hb : 0 < β)
    (hh : ‖H x‖ ≤ c/s) (hg : ‖G‖ ≤ s/β) (hn : ‖K‖ ≤ s)
    (hk : ∀ u, H (K u) = K (H u)) (he : G-K = K*W*K)
    (hr : ∀ u, ‖H u‖ ≤ 64/t*‖K u‖) :
    t*‖branch H K W x‖ ≤ 64*(c/β+c) := by
  have h₁ : ‖G (H x)‖ ≤ c/β := pulse_norm H G x hs hb hh hg
  have h₂ : ‖K (H x)‖ ≤ c :=
    (K.le_opNorm _).trans ((mul_le_mul hn hh (norm_nonneg _) hs.le).trans_eq
      (by field_simp))
  have h₃ : K (W (K (H x))) = G (H x) - K (H x) := (DFunLike.congr_fun he _).symm
  rw [branch,hk]
  refine (mul_le_mul_of_nonneg_left (hr _) ht.le).trans ?_
  rw [h₃,← mul_assoc,mul_div_cancel₀ _ ht.ne']
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) (by norm_num)

end Critical.Tangent.GreenSum
