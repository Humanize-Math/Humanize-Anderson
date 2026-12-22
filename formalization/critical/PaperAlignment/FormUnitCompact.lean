import PaperAlignment.FormUnitDilation

/-! Strong convergence of the rescaling maps for moving radii. -/
noncomputable section
namespace Critical.Form.Units
open FixedMass PAM4D MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3000

variable {a b t : ℝ} (ha : 0 < a)
local notation "μ" => (volume : Measure (Coordinates 4))



theorem compose (ha : 0 < a) (hb : 0 < b) (f : H) :
    dilate ha (dilate hb f) = dilate (mul_pos ha hb) f := by
  apply Lp.ext
  refine (dilate_coe ha (act hb f)).trans (Filter.EventuallyEq.trans ?_ (act (mul_pos ha hb) f).symm)
  refine .of_forall fun x => ?_
  rw [scaled,scaled,scaled,smul_smul,mul_comm b a,mul_pow,← mul_assoc]

variable {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)

theorem compact (h : Tendsto r atTop (𝓝 1)) (g : X → ℝ) (hg : Continuous g)
    (hc : HasCompactSupport g) (hLp : MemLp g 2 μ) :
    Tendsto (fun n => dilate (hr n) (hLp.toLp g)) atTop (𝓝 (hLp.toLp g)) := by
  let u := hLp.toLp g
  let V (n : ℕ) := dilate (hr n) u
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  let M := max 0 B
  have hM : 0 ≤ M := le_max_left _ _
  have hG (x : Coordinates 4) : ‖g x‖ ≤ M := by
    by_cases h : x ∈ tsupport g
    · exact (hB x h).trans (le_max_right _ _)
    · have hZ : g x = 0 := by
        by_contra hn
        exact h (subset_closure (show x ∈ Function.support g from hn))
      rw [hZ,norm_zero]
      exact hM

  let F (n : ℕ) (x : X) := g x * scaled (r n) g x
  have hF (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (show Continuous (F n) by unfold F scaled; fun_prop).aestronglyMeasurable
  have hBound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖F n x‖ ≤ ‖g x‖ * (4*M) := by
    filter_upwards [h.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with n hn
    refine .of_forall fun x => ?_
    dsimp only [F,scaled]
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (by nlinarith [hr n] : r n^2 ≤ 4)
      (hG _) (norm_nonneg _) (by norm_num)) (norm_nonneg _)
  have hInt : Integrable (fun x => ‖g x‖ * (4*M)) :=
    (hg.integrable_of_hasCompactSupport hc).norm.mul_const _
  have hPoint (x : X) : Tendsto (fun n => F n x) atTop (𝓝 (g x ^ (2 : ℕ))) := by
    simpa only [F,scaled,pow_two,one_mul,one_smul] using
      ((h.pow 2).mul (hg.continuousAt.tendsto.comp (h.smul (tendsto_const_nhds (x := x))))).const_mul (g x)
  have hLim := tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖ * (4*M))
    (.of_forall hF) hBound hInt (.of_forall hPoint)
  have hNorm : (∫ x, g x ^ (2 : ℕ)) = ‖u‖ ^ (2 : ℕ) := by
    rw [← square]
    exact integral_congr_ae (hLp.coeFn_toLp.symm.mono fun _ hx => congrArg (fun z : ℝ => z ^ (2 : ℕ)) hx)
  have hPair (n : ℕ) : (∫ x, F n x) = ⟪V n,u⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hLp.coeFn_toLp,dilate_coe (hr n) hLp.coeFn_toLp] with x h₁ h₂
    change F n x = ⟪V n x,u x⟫_ℝ
    rw [h₁,h₂,RCLike.inner_apply',RCLike.conj_to_real]
    exact mul_comm _ _
  rw [hNorm] at hLim
  have hLim' := hLim.congr' (.of_forall hPair)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε₂ : ‖u‖ ^ 2 - ε ^ 2 / 2 < ‖u‖ ^ 2 := by nlinarith only [sq_pos_of_pos hε]
  filter_upwards [hLim'.eventually (lt_mem_nhds hε₂)] with n hn
  change dist (V n) u < ε
  have hSq : ‖V n-u‖ ^ (2 : ℕ) < ε ^ 2 := by
    rw [norm_sub_sq_real,show ‖V n‖ = ‖u‖ from (dilate (hr n)).norm_map u]
    linarith only [hn]
  rw [dist_eq_norm]
  exact lt_of_not_ge fun h => (not_lt_of_ge (pow_le_pow_left₀ hε.le h 2)) hSq

end Critical.Form.Units
