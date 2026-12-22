import Critical.TangentFlowStencilForce

noncomputable section
namespace Critical.Tangent.Cubic.Feed
set_option maxHeartbeats 260000

/-- The diagonal product left after differentiating the correction
`2 K(0) Z(0) D'`. Here P is the heat derivative times the ordinary
mean, B is the fixed tangent and d is the kinetic symbol. -/
def remain (P P₀ B B₀ d w : ℂ) : ℂ :=
  2*P*B - 2*P₀*B₀ + 2*P₀*d + w*P₀*d

theorem remain_bound {P P₀ B B₀ d w : ℂ} {s Q G L : ℝ}
    (hs : 0 ≤ s) (hP : ‖P‖ ≤ Q) (h₀ : ‖P₀‖ ≤ Q) (hw : ‖w‖ ≤ Q)
    (hp : ‖P-P₀‖ ≤ s*Q) (hb : s*‖B₀‖ ≤ G) (hg : ‖B+d-B₀‖ ≤ G) (hd : ‖d‖ ≤ L) :
    ‖remain P P₀ B B₀ d w‖ ≤ 4*Q*G + 2*s*Q*L + Q*Q*L := by
  have hq := (norm_nonneg _).trans hP
  have h₁ : ‖(P-P₀)*B₀‖ ≤ Q*G := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans ?_
    rw [mul_comm s Q,mul_assoc]
    exact mul_le_mul_of_nonneg_left hb hq
  have h₂ : ‖P*(B+d-B₀)‖ ≤ Q*G := by
    rw [norm_mul]
    exact mul_le_mul hP hg (norm_nonneg _) hq
  have h₃ : ‖(P-P₀)*d‖ ≤ s*Q*L := by
    rw [norm_mul]
    exact mul_le_mul hp hd (norm_nonneg _) (mul_nonneg hs hq)
  have h₄ : ‖w*P₀*d‖ ≤ Q*Q*L := by
    rw [norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul hw h₀ (norm_nonneg _) hq) hd
      (norm_nonneg _) (mul_nonneg hq hq)
  rw [show remain P P₀ B B₀ d w =
      2*((P-P₀)*B₀ + P*(B+d-B₀) - (P-P₀)*d) + w*P₀*d by unfold remain; ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ h₄)
  rw [norm_mul,Complex.norm_ofNat]
  have h₅ := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add h₁ h₂)) h₃)
  linarith only [h₅]

end Critical.Tangent.Cubic.Feed
