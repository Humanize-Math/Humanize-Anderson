import Critical.PivotRow

/-! Exact simultaneous cancellation from two first variation
estimates. The covariance estimate is only used on the line where
the mean vanishes, and only for a bounded interval of slopes. -/
noncomputable section
namespace Critical.Tangent.Match
open Filter Set Topology
set_option maxHeartbeats 320000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c d N g Q e l a w t u v : ℝ}

structure Estimates (f b : Row E) (c d N g : ℝ) : Prop where
  lead : |d| ≤ c
  mass : |f (0,1,0,0)+1| ≤ 1/20
  response : ∀ w, |w| ≤ (2+c)*(g^2)^2 → |f (1,0,w,0)| ≤ N/2
  covariance : ∀ a w, |a| ≤ N → |w| ≤ (2+c)*(g^2)^2 → f (1,a,w,0) = 0 →
    |b (1,a,w,0) - (w+d*(g^2)^2)| ≤ c*(g^2)^2*N^(-1/50:ℝ)

structure Matched (f b : Row E) (c d N g a w : ℝ) : Prop where
  mass : f (1,a,w,0) = 0
  variance : b (1,a,w,0) = 0
  small : |a| ≤ N
  slope : |w| ≤ (2+c)*(g^2)^2
  drift : |w+d*(g^2)^2| ≤ c*(g^2)^2*N^(-1/50:ℝ)

namespace Estimates
variable {f b : Row E} (h : Estimates f b c d N g)
include h

theorem lower : 1/2 ≤ |f (0,1,0,0)| := by
  linarith only [(abs_le.mp h.mass).2,neg_le_abs (f (0,1,0,0))]

theorem reg : f (0,1,0,0) ≠ 0 :=
  abs_pos.mp ((by norm_num : (0:ℝ) < 1/2).trans_le h.lower)

theorem scalar (hn : 0 ≤ N) (hw : |w| ≤ (2+c)*(g^2)^2) :
    |along f w| ≤ N := by
  rw [along,abs_div,abs_neg,div_le_iff₀ (abs_pos.mpr h.reg)]
  exact (h.response w hw).trans (by linarith only [mul_le_mul_of_nonneg_left h.lower hn])

theorem approx (hn : 0 ≤ N) (hw : |w| ≤ (2+c)*(g^2)^2) :
    |reduced f b w - (w+d*(g^2)^2)| ≤ c*(g^2)^2*N^(-1/50:ℝ) :=
  h.covariance _ _ (h.scalar hn hw) hw (cancel f h.reg w)

theorem endpoints (hn : 0 ≤ N) (hg : 0 < g) (hc : c*N^(-1/50:ℝ) ≤ 1) :
    let T := (2+c)*(g^2)^2
    0 < T ∧ reduced f b (-T) < 0 ∧ 0 < reduced f b T := by
  intro T
  have hd := (abs_nonneg _).trans h.lead
  have hp : 0 < T := by unfold T; positivity
  have hu := mul_le_mul_of_nonneg_right hc (sq_nonneg (g^2))
  have hl := (abs_le.mp (h.approx hn (w := -T) (by rw [abs_neg,abs_of_pos hp]))).2
  have hr := (abs_le.mp (h.approx hn (w := T) (by rw [abs_of_pos hp]))).1
  refine ⟨hp,?_,?_⟩
  · unfold T at *
    linarith only [hl,hu,mul_le_mul_of_nonneg_right (abs_le.mp h.lead).2 (sq_nonneg (g^2)),
      sq_pos_of_pos (sq_pos_of_pos hg)]
  unfold T at *
  linarith only [hr,hu,mul_le_mul_of_nonneg_right (abs_le.mp h.lead).1 (sq_nonneg (g^2)),
    sq_pos_of_pos (sq_pos_of_pos hg)]

theorem solve (hn : 0 ≤ N) (hg : 0 < g) (hc : c*N^(-1/50:ℝ) ≤ 1) :
    ∃ a w, Matched f b c d N g a w ∧
      ∀ a' w', f (1,a',w',0) = 0 → b (1,a',w',0) = 0 → a' = a ∧ w' = w := by
  obtain ⟨ht,hl,hr⟩ := h.endpoints hn hg hc
  rw [formula] at hl hr
  obtain ⟨w,hw,hunique⟩ := bracket hl hr ht
  have hu := localize hl hr ht hw
  have hb : reduced f b w = 0 := (formula _ _ _).trans hw
  refine ⟨along f w,w,⟨cancel f h.reg _,hb,h.scalar hn hu,hu,?_⟩,?_⟩
  · have hh := h.approx hn hu
    rwa [hb,zero_sub,abs_neg] at hh
  intro a' w' h₁ h₂
  rw [solved f h.reg h₁] at h₂ ⊢
  have he := hunique w' ((formula f b w').symm.trans h₂)
  exact ⟨congrArg (along f) he,he⟩

end Estimates
end Critical.Tangent.Match
