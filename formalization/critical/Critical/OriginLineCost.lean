import Critical.LoopJetUniform

/-! The previous line majorant has uniformly bounded mass after
multiplication by the fourth power of the cutoff. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set FixedMass PAM4D
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 320000
variable (m : UnitTorusMollifier)

theorem line_cost :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ L : ℝ in atTop, Summable (lineBound m L⁻¹) ∧
      (∑' k, lineBound m L⁻¹ k) ≤ L^4*A := by
  obtain ⟨C,hC,h⟩ := strength_bound m
  obtain ⟨R,hR⟩ := eventually_atTop.1 h
  obtain ⟨B,h₀,hB⟩ := covariance_bound m
  have ht : Tendsto (fun L : ℝ => L * Real.exp (-1)) atTop atTop :=
    tendsto_id.atTop_mul_const (Real.exp_pos _)
  refine ⟨Real.exp (-1)^4*B + 2*Real.exp 1^4*C,by positivity,?_⟩
  filter_upwards [summable_line m,eventually_gt_atTop (0:ℝ),ht.eventually (eventually_ge_atTop R),
    ht.eventually (eventually_ge_atTop (2:ℝ)),ht.eventually (eventually_ge_atTop (4*m.radius))]
    with L hs hl hr h₁ h₂
  have hi := hB h₁ h₂
  simp only [mul_inv,← Real.exp_neg] at hi
  let F (k : Fin 4 → ℤ) (t : ℝ) := |change m (L⁻¹ * Real.exp (-t)) k|
  have hc (k : Fin 4 → ℤ) : Continuous (F k) := (change_line m L⁻¹ k).abs
  have hb (s : Finset (Fin 4 → ℤ)) (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      ∑ k ∈ s, F k t ≤ (L * Real.exp 1)^4*C := by
    have hh : R ≤ L * Real.exp t :=
      hr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.1) hl.le)
    obtain ⟨is,bs⟩ := hR _ hh
    simp only [mul_inv,← Real.exp_neg] at is bs
    refine (Finset.sum_le_sum (s := s) (fun k _ => change_le_strength m _ k)).trans
      ((is.sum_le_tsum s (fun k _ => abs_nonneg _)).trans (bs.trans ?_))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2) hl.le) 4) hC.le
  refine ⟨hs,le_of_tendsto' hs.hasSum ?_⟩
  intro s
  change (∑ k ∈ s, (covariance m (L⁻¹ * Real.exp (-(-1:ℝ))) k +
    ∫ t in (-1:ℝ)..1, F k t)) ≤ _
  rw [Finset.sum_add_distrib,← intervalIntegral.integral_finset_sum
    (fun k _ => (hc k).intervalIntegrable _ _)]
  have he : (∫ t in (-1:ℝ)..1, ∑ k ∈ s, F k t) ≤
      ∫ _ in (-1:ℝ)..1, (L * Real.exp 1)^4*C :=
    intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1)
    ((continuous_finset_sum s (fun k _ => hc k)).intervalIntegrable _ _)
    intervalIntegrable_const (hb s)
  have hn := (hi.1.sum_le_tsum s (fun k _ => covariance_nn _ _ _)).trans hi.2
  rw [intervalIntegral.integral_const,smul_eq_mul] at he
  exact (add_le_add hn he).trans_eq (by ring)

theorem line_step {ε h A : ℝ} (k : Fin 4 → ℤ) (hh : h ∈ Icc (-1:ℝ) 1)
    (ha : ∀ t ∈ Icc (-1:ℝ) 1, |change m (ε * Real.exp (-t)) k| ≤ A) :
    |covariance m (ε * Real.exp (-h)) k - covariance m ε k| ≤ |h| * A := by
  have hd := change_at m ε
  have hm := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hd z k).differentiableAt)
    (fun z hz => by rw [(hd z k).deriv,Real.norm_eq_abs]; exact ha _ hz)
    (show (0:ℝ) ∈ Icc (-1:ℝ) 1 by constructor <;> norm_num) hh
  simpa only [Real.norm_eq_abs,neg_zero,Real.exp_zero,mul_one,sub_zero,mul_comm A] using hm

end Critical.TwoLoop.Return
