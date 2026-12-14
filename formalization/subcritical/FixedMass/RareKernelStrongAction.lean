import FixedMass.RareKernelCompactAction
import FixedMass.RareGlobalHeat

/-! Compact localization of the input and a uniform Schur bound give
strong convergence for all L² inputs. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 3200000 in
theorem tendsto_rareProfile_kernel_operators_of_bounds
    (K : ℕ → Coordinates 4 × Coordinates 4 → ℂ) (V : Coordinates 4 × Coordinates 4 → ℂ)
    (hK : ∀ n, Measurable (K n)) (hV : Measurable V)
    (hLimit : ∀ x y, Tendsto (fun n ↦ K n (x,y)) atTop (𝓝 (V (x,y))))
    (T : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2) (S : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    {C : ℝ} (hC : 0 ≤ C) (hT : ∀ᶠ n in atTop, ‖T n‖ ≤ C) (hS : ‖S‖ ≤ C)
    (hTN : ∀ n u, ⇑(T n u) =ᵐ[volume] (fun x ↦ (∫ y,K n (x,y)*(u y:ℂ)).re))
    (hSN : ∀ u, ⇑(S u) =ᵐ[volume] (fun x ↦ (∫ y,V (x,y)*(u y:ℂ)).re))
    (hBound : ∀ M : ℝ, ∃ A γ : ℝ, 0 ≤ A ∧ 0 < γ ∧
      ∀ᶠ n in atTop, ∀ x y, y ∈ closedBall (0:Coordinates 4) M → ‖K n (x,y)‖ ≤ A*Real.exp (-(γ*‖x‖)))
    (f : ℕ → EuclideanRealL2) (u : EuclideanRealL2) (hU : Tendsto f atTop (𝓝 u)) :
    Tendsto (fun n ↦ T n (f n)) atTop (𝓝 (S u)) := by
  have hStrong (g : EuclideanRealL2) : Tendsto (fun n ↦ T n g) atTop (𝓝 (S g)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    let ζ := ε/(4*(C+1))
    have hζ : 0 < ζ := by dsimp only [ζ]; positivity
    obtain ⟨N,hN⟩ := ((tendsto_rareL2_square_tail g 0).eventually (gt_mem_nhds (sq_pos_of_pos hζ))).exists
    let M : ℝ := 0+N
    let E := closedBall (0:Coordinates 4) M
    have hE : MeasurableSet E := isClosed_closedBall.measurableSet
    let v := E.indicator g
    have hv (x : Coordinates 4) (hx : x ∉ E) : v x = 0 := indicator_of_not_mem hx _
    have hvM : Measurable v := (Lp.stronglyMeasurable g).measurable.indicator hE
    haveI : IsFiniteMeasure ((volume : Measure (Coordinates 4)).restrict E) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
    have hvI : Integrable v :=
      (integrable_indicator_iff hE).mpr ((Lp.memLp g).restrict E |>.integrable (by norm_num))
    have hLp : MemLp v 2 volume := (Lp.memLp g).indicator hE
    let w : EuclideanRealL2 := hLp.toLp v
    have hw : ⇑w =ᵐ[volume] v := hLp.coeFn_toLp
    have hErr : ‖g-w‖ < ζ := by
      have hh : ‖g-w‖^2 = ∫ x in Eᶜ, (g x)^2 := by
        rw [← rareL2_integral_sq,← integral_indicator hE.compl]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub g w,hw] with x hx hx'
        rw [hx,Pi.sub_apply,hx']
        by_cases hxE : x ∈ E
        · rw [indicator_of_not_mem (show x ∉ Eᶜ from not_not.mpr hxE),show v x = g x from indicator_of_mem hxE _,
            sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)]
        · rw [indicator_of_mem (show x ∈ Eᶜ from hxE),hv x hxE,sub_zero]
      exact (sq_lt_sq₀ (norm_nonneg _) hζ.le).mp (hh.trans_lt hN)
    obtain ⟨A,γ,hA,hγ,hB⟩ := hBound M
    obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 hB
    have hShift : Tendsto (fun n : ℕ ↦ n+N₀) atTop atTop :=
      (tendsto_add_atTop_iff_nat N₀).mpr (show Tendsto (id : ℕ → ℕ) atTop atTop from tendsto_id)
    obtain ⟨a,b,ha,hb,hConv⟩ :=
      tendsto_rareProfile_kernel_action_of_compact_source (fun n ↦ K (n+N₀)) V (fun n ↦ hK _)
        hV (fun x y ↦ (hLimit x y).comp hShift) v hvM hvI hA hγ hv
        (fun n ↦ hN₀ _ (Nat.le_add_left _ _))
    have ha' (n : ℕ) : a n = T (n+N₀) w := by
      apply Lp.ext
      filter_upwards [ha n,hTN (n+N₀) w] with x h₁ h₂
      rw [h₁,h₂]
      have h := integral_congr_ae (μ := (volume : Measure (Coordinates 4)))
        (hw.mono fun y hy ↦ congrArg (fun z : ℝ ↦ K (n+N₀) (x,y)*(z:ℂ)) hy)
      exact congrArg Complex.re h.symm
    have hb' : b = S w := by
      apply Lp.ext
      filter_upwards [hb,hSN w] with x h₁ h₂
      rw [h₁,h₂]
      have h := integral_congr_ae (μ := (volume : Measure (Coordinates 4)))
        (hw.mono fun y hy ↦ congrArg (fun z : ℝ ↦ V (x,y)*(z:ℂ)) hy)
      exact congrArg Complex.re h.symm
    rw [hb'] at hConv
    have hConv' : Tendsto (fun n ↦ T n w) atTop (𝓝 (S w)) :=
      (tendsto_add_atTop_iff_nat N₀).mp (hConv.congr ha')
    filter_upwards [Metric.tendsto_nhds.mp hConv' (ε/2) (by positivity),hT] with n hn hTn
    rw [dist_eq_norm] at hn ⊢
    have hT' : ‖T n g-T n w‖ ≤ C*‖g-w‖ := by
      rw [← map_sub]
      exact ((T n).le_opNorm _).trans (mul_le_mul_of_nonneg_right hTn (norm_nonneg _))
    have hS' : ‖S w-S g‖ ≤ C*‖g-w‖ := by
      rw [norm_sub_rev,← map_sub]
      exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
    have hζ' : C*ζ ≤ ε/4 := by
      dsimp only [ζ]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0 < 4*(C+1))).mpr
      nlinarith only [hε.le]
    calc
      _ = ‖(T n g-T n w)+((T n w-S w)+(S w-S g))‖ := by congr 1; abel
      _ ≤ ‖T n g-T n w‖+(‖T n w-S w‖+‖S w-S g‖) :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ < ε := by
        have hSmall := (mul_le_mul_of_nonneg_left hErr.le hC).trans hζ'
        linarith only [hT'.trans hSmall,hS'.trans hSmall,hn]
  have hErr : Tendsto (fun n ↦ T n (f n-u)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hε' : 0 < ε/(C+1) := by positivity
    filter_upwards [Metric.tendsto_nhds.mp hU (ε/(C+1)) hε',hT] with n hn hTn
    rw [dist_zero_right]
    have h := ((T n).le_opNorm (f n-u)).trans
      (mul_le_mul_of_nonneg_right hTn (norm_nonneg _))
    have hC' : C*(ε/(C+1)) < ε := by
      rw [← mul_div_assoc]
      exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith only [hε])
    rw [dist_eq_norm] at hn
    exact h.trans_lt ((mul_le_mul_of_nonneg_left hn.le hC).trans_lt hC')
  have hh := hErr.add (hStrong u)
  rw [zero_add] at hh
  refine hh.congr fun n ↦ ?_
  change T n (f n-u)+T n u = T n (f n)
  rw [← map_add,sub_add_cancel]

end FixedMass
