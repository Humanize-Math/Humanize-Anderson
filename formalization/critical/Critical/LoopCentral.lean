import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A central difference is an exact second derivative at
an interior point, even when the curvature changes sign. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter Set
open scoped Topology
set_option maxHeartbeats 160000
variable {a b A B t u η x y z r R M : ℝ}

theorem middle {f g h : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (h t) t) :
    ∃ c ∈ Ioo (-1:ℝ) 1, f 1 - 2*f 0 + f (-1) = h c := by
  let d := f 1 - 2*f 0 + f (-1)
  let e := (f 1 - f (-1))/2
  let F (t : ℝ) := f t - e*t - d/2*t^2
  let G (t : ℝ) := g t - e - d*t
  have hF (t) : HasDerivAt F (G t) t := by
    convert ((hf t).sub ((hasDerivAt_id' t).const_mul e)).sub
      (((hasDerivAt_id' t).pow 2).const_mul (d/2)) using 1
    unfold G
    ring
  have hG (t) : HasDerivAt G (h t - d) t := by
    simpa only [mul_one] using ((hg t).sub_const e).sub ((hasDerivAt_id' t).const_mul d)
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
  have hc' : Continuous G := continuous_iff_continuousAt.mpr fun t => (hG t).continuousAt
  obtain ⟨x,hx,h₁⟩ := exists_hasDerivAt_eq_zero (f' := G) (neg_lt_zero.mpr zero_lt_one)
    hc.continuousOn (by unfold F e d;ring) (fun u _ => hF u)
  obtain ⟨y,hy,h₂⟩ := exists_hasDerivAt_eq_zero (f' := G) zero_lt_one
    hc.continuousOn (by unfold F e d;ring) (fun u _ => hF u)
  obtain ⟨c,hc,h₃⟩ := exists_hasDerivAt_eq_zero (f' := fun t => h t-d) (hx.2.trans hy.1)
    hc'.continuousOn (h₁.trans h₂.symm) (fun u _ => hG u)
  exact ⟨c,⟨hx.1.trans hc.1,hc.2.trans hy.2⟩,(sub_eq_zero.mp h₃).symm⟩

theorem central {f g h j : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (h t) t) (hh : ∀ t, HasDerivAt h (j t) t)
    (hb : ∀ t, |j t| ≤ M) :
    |f 1 - 2*f 0 + f (-1) - h 0| ≤ M := by
  obtain ⟨c,hc,he⟩ := middle hf hg
  rw [he]
  have hu : ‖h c - h 0‖ ≤ M*‖c-(0:ℝ)‖ :=
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hh t).differentiableAt)
      (fun t _ => by rw [(hh t).deriv,Real.norm_eq_abs]; exact hb t) trivial trivial
  rw [sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at hu
  exact hu.trans (mul_le_of_le_one_right ((abs_nonneg _).trans (hb 0))
    (abs_le.mpr ⟨hc.1.le,hc.2.le⟩))

end Critical.TwoLoop.Return.Difference
