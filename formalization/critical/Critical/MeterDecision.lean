import Critical.MeterChord
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! No derivative of the Rayleigh infimum is required at a safe
site. The additional switch term has a smooth minimum there,
including at either threshold. -/
noncomputable section
namespace Critical.Shield
open Filter Topology
set_option maxHeartbeats 320000

private theorem flat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℕ → E} {x : E} {θ : ℕ → ℝ} {M : ℝ} {F : E → ℝ}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 x))
    (hθ : ∀ᶠ n in atTop, θ n ≠ 0)
    (hu : ∀ᶠ n in atTop, ‖a n - b n‖ ≤ |θ n| * M) (hm : 0 < M)
    (hd : HasStrictFDerivAt F (0 : E →L[ℝ] ℝ) x) :
    Tendsto (fun n => (θ n)⁻¹ • (F (a n)-F (b n))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  let r := ε/2/M
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [hu,hθ,(ha.prodMk_nhds hb).eventually (hd.isLittleO.def hr)] with n hn ht hp
  change ‖F (a n)-F (b n) - (0:E →L[ℝ] ℝ) (a n-b n)‖ ≤ r*‖a n-b n‖ at hp
  rw [ContinuousLinearMap.zero_apply,sub_zero] at hp
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_lt_iff₀ (abs_pos.mpr ht)]
  apply (hp.trans (mul_le_mul_of_nonneg_left hn hr.le)).trans_lt
  rw [mul_left_comm r,show r*M = ε/2 from div_mul_cancel₀ _ hm.ne']
  exact mul_lt_mul_of_pos_left (half_lt_self he) (abs_pos.mpr ht)

theorem Chord.decision_rate {a b r s θ : ℕ → ℝ} {x v y H δ L : ℝ}
    (h : Chord θ a b x v) (hr : Tendsto r atTop (𝓝 y)) (hs : Tendsto s atTop (𝓝 y))
    (hL : 0 ≤ L) (hu : ∀ᶠ n in atTop, |r n-s n| ≤ |θ n| * L)
    (hh : 0 < H) (hd : 0 < δ) (hg : 6*δ ≤ y ∨ 2*H ≤ x) :
    Tendsto (fun n => (θ n)⁻¹ •
      (decision H δ (a n) (r n) - decision H δ (b n) (s n))) atTop
      (𝓝 (fderiv ℝ (first H) x v)) := by
  let F (z : ℝ × ℝ) := (1-first H z.1)*second δ z.2
  have hc : ContDiff ℝ 1 F :=
    (contDiff_const.sub (((first_smooth H).of_le (by simp)).comp contDiff_fst)).mul
      (((second_smooth δ).of_le (by simp)).comp contDiff_snd)
  have he : F (x,y) = 0 := by
    rcases hg with h₁|h₁
    · simp [F,second_off hd h₁]
    · simp [F,first_on hh h₁]
  have hm : IsLocalMin F (x,y) := by
    refine .of_forall fun z => ?_
    rw [he]
    exact mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))
      (Real.smoothTransition.nonneg _)
  have hf := hc.hasStrictFDerivAt (x := (x,y)) le_rfl
  rw [hm.fderiv_eq_zero] at hf
  let M := ‖v‖+1+L
  have hb : ∀ᶠ n in atTop, ‖(a n,r n)-(b n,s n)‖ ≤ |θ n| * M := by
    filter_upwards [h.bound,hu] with n hn hu'
    rw [Prod.norm_def,Prod.snd_sub,Prod.fst_sub,Real.norm_eq_abs (r n-s n)]
    exact max_le (hn.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hL)
      (abs_nonneg _))) (hu'.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (by positivity)) (abs_nonneg _)))
  have ht := flat (h.fst.prodMk_nhds hr) (h.snd.prodMk_nhds hs) h.ne hb
    (by unfold M; positivity) hf
  have hk := ((h.map ((first_smooth H).hasStrictFDerivAt (x := x) (by simp))).vel).add ht
  rw [add_zero] at hk
  apply hk.congr
  intro n
  unfold decision
  rw [add_sub_add_comm,smul_add]

end Critical.Shield
