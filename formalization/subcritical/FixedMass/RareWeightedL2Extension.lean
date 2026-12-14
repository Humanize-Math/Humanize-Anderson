import FixedMass.RareWeightedTestDensity

/-! Weighted estimates checked on one countable family extend after taking
the selected limit. The approximations all have the same compact support. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal Topology

noncomputable section
namespace FixedMass

theorem rare_weighted_limit_bound_on_ball
    (R : ℝ) (seq : ℕ → C(Coordinates 4, ℝ)) (f : C(Coordinates 4, ℝ))
    (hseq : ∀ n x, x ∉ closedBall (0 : Coordinates 4) R → seq n x = 0)
    (hf : ∀ x, x ∉ closedBall (0 : Coordinates 4) R → f x = 0)
    (hDense : ∀ ε > (0 : ℝ), ∃ n, ∀ x, (1+‖x‖)^12*‖seq n x-f x‖ < ε)
    (v : ℕ → EuclideanRealL2) (u : EuclideanRealL2)
    (hv : ∀ n, ⇑(v n) =ᵐ[volume] seq n) (hu : ⇑u =ᵐ[volume] f)
    (F : EuclideanRealL2 → ℝ) (hF : Continuous F)
    {C A : ℝ} (hA : ∀ x, (1+‖x‖)^12*‖f x‖ ≤ A)
    (hBound : ∀ n B, (∀ x, (1+‖x‖)^12*‖seq n x‖ ≤ B) → ‖F (v n)‖ ≤ C*B) :
    ‖F u‖ ≤ C*A := by
  let ε (n : ℕ) := ((n : ℝ)+1)⁻¹
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hε₀ : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop)
  choose ix hix using fun n ↦ hDense (ε n) (hε n)
  let K := closedBall (0 : Coordinates 4) R
  have hK : IsCompact K := isCompact_closedBall _ _
  let w (x : Coordinates 4) : ℝ := K.indicator (fun _ ↦ 1) x
  have hw : MemLp w 2 volume :=
    memLp_indicator_const _ hK.measurableSet _ (Or.inr hK.measure_lt_top.ne)
  let z := hw.toLp w
  have hNorm (n : ℕ) : ‖v (ix n)-u‖ ≤ ε n*‖z‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (v (ix n)) u, hv (ix n),hu,hw.coeFn_toLp] with x hd hv' hu' hz
    rw [hd,Pi.sub_apply,hv',hu',hz]
    by_cases hx : x ∈ K
    · rw [show w x = 1 from indicator_of_mem hx _,norm_one,mul_one]
      have hWeight : 1 ≤ (1+‖x‖)^12 := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
      exact (le_mul_of_one_le_left (norm_nonneg _) hWeight).trans (hix n x).le
    · rw [hseq _ _ hx,hf _ hx,sub_self,norm_zero,show w x = 0 from indicator_of_not_mem hx _,
        norm_zero,mul_zero]
  have hV : Tendsto (fun n ↦ v (ix n)) atTop (𝓝 u) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ ↦ norm_nonneg _) hNorm
    simpa only [zero_mul] using hε₀.mul_const ‖z‖
  have hall (n : ℕ) : ‖F (v (ix n))‖ ≤ C*(A+ε n) := by
    refine hBound _ _ (fun x ↦ ?_)
    calc
      _ = (1+‖x‖)^12*‖(seq (ix n) x-f x)+f x‖ := by rw [sub_add_cancel]
      _ ≤ (1+‖x‖)^12*(‖seq (ix n) x-f x‖+‖f x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ A+ε n := by rw [mul_add]; linarith only [hA x,(hix n x).le]
  have hRight : Tendsto (fun n ↦ C*(A+ε n)) atTop (𝓝 (C*A)) := by
    simpa only [add_zero] using (hε₀.const_add A).const_mul C
  exact le_of_tendsto_of_tendsto ((hF.tendsto u).comp hV).norm hRight (.of_forall hall)

end FixedMass
