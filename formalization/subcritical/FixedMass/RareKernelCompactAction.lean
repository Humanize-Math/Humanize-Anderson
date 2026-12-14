import FixedMass.RareRoughProfileExponential
import FixedMass.RareEuclideanHeat
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Compactly supported inputs allow passage from pointwise convergence
of the centered kernels to convergence in L² of their images. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 3200000 in
theorem tendsto_rareProfile_kernel_action_of_compact_source
    (K : ℕ → Coordinates 4 × Coordinates 4 → ℂ) (V : Coordinates 4 × Coordinates 4 → ℂ)
    (hK : ∀ n, Measurable (K n)) (hV : Measurable V)
    (hLimit : ∀ x y, Tendsto (fun n ↦ K n (x,y)) atTop (𝓝 (V (x,y))))
    (f : Coordinates 4 → ℝ) (hf : Measurable f) (hfI : Integrable f)
    {M A γ : ℝ} (hA : 0 ≤ A) (hγ : 0 < γ)
    (hSupport : ∀ y, y ∉ closedBall (0:Coordinates 4) M → f y = 0)
    (hBound : ∀ n x y, y ∈ closedBall (0:Coordinates 4) M →
      ‖K n (x,y)‖ ≤ A*Real.exp (-(γ*‖x‖))) :
    let a (n : ℕ) (x : Coordinates 4) := (∫ y,K n (x,y)*(f y:ℂ)).re
    let b (x : Coordinates 4) := (∫ y,V (x,y)*(f y:ℂ)).re
    ∃ (u : ℕ → EuclideanRealL2) (v : EuclideanRealL2),
      (∀ n, ⇑(u n) =ᵐ[volume] a n) ∧ ⇑v =ᵐ[volume] b ∧ Tendsto u atTop (𝓝 v) := by
  intro a b
  let D (x : Coordinates 4) := A*Real.exp (-(γ*‖x‖))
  let C := ∫ y,|f y|
  let w (x : Coordinates 4) := C*D x
  have hD (x : Coordinates 4) : 0 ≤ D x := mul_nonneg hA (Real.exp_pos _).le
  have hC : 0 ≤ C := integral_nonneg (fun _ ↦ abs_nonneg _)
  have hw (x : Coordinates 4) : 0 ≤ w x := mul_nonneg hC (hD x)
  have hBound' (x y : Coordinates 4) (hy : y ∈ closedBall (0:Coordinates 4) M) :
      ‖V (x,y)‖ ≤ D x :=
    le_of_tendsto (hLimit x y).norm (.of_forall fun n ↦ hBound n x y hy)
  have hDom (n : ℕ) (x y : Coordinates 4) : ‖K n (x,y)*(f y:ℂ)‖ ≤ D x*|f y| := by
    by_cases hy : y ∈ closedBall (0:Coordinates 4) M
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hBound n x y hy) (abs_nonneg _)
    · rw [hSupport y hy]
      simp only [Complex.ofReal_zero,mul_zero,norm_zero,abs_zero,le_refl]
  have hDom' (x y : Coordinates 4) : ‖V (x,y)*(f y:ℂ)‖ ≤ D x*|f y| := by
    by_cases hy : y ∈ closedBall (0:Coordinates 4) M
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hBound' x y hy) (abs_nonneg _)
    · rw [hSupport y hy]
      simp only [Complex.ofReal_zero,mul_zero,norm_zero,abs_zero,le_refl]
  have hMeas (n : ℕ) : Measurable (fun z : Coordinates 4 × Coordinates 4 ↦ K n z*(f z.2:ℂ)) :=
    (hK n).mul (Complex.continuous_ofReal.measurable.comp (hf.comp measurable_snd))
  have hMeas' : Measurable (fun z : Coordinates 4 × Coordinates 4 ↦ V z*(f z.2:ℂ)) :=
    hV.mul (Complex.continuous_ofReal.measurable.comp (hf.comp measurable_snd))
  have ha (n : ℕ) : Measurable (a n) := Complex.continuous_re.measurable.comp
    (hMeas n).stronglyMeasurable.integral_prod_right'.measurable
  have hb : Measurable b := Complex.continuous_re.measurable.comp
    hMeas'.stronglyMeasurable.integral_prod_right'.measurable
  have hRow (x : Coordinates 4) : Integrable (fun y ↦ D x*|f y|) := by
    simpa only [Real.norm_eq_abs] using hfI.norm.const_mul (D x)
  have hI (n : ℕ) (x : Coordinates 4) : Integrable (fun y ↦ K n (x,y)*(f y:ℂ)) :=
    (hRow x).mono' ((hMeas n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall fun y ↦ hDom n x y)
  have hI' (x : Coordinates 4) : Integrable (fun y ↦ V (x,y)*(f y:ℂ)) :=
    (hRow x).mono' (hMeas'.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall fun y ↦ hDom' x y)
  have hAn (n : ℕ) (x : Coordinates 4) : ‖a n x‖ ≤ w x := by
    change |(∫ y,K n (x,y)*(f y:ℂ)).re| ≤ _
    exact (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans
      ((integral_mono (hI n x).norm (hRow x) (hDom n x)).trans_eq (by
        dsimp only [w,C]
        rw [integral_const_mul,mul_comm])))
  have hBn (x : Coordinates 4) : ‖b x‖ ≤ w x := by
    change |(∫ y,V (x,y)*(f y:ℂ)).re| ≤ _
    exact (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans
      ((integral_mono (hI' x).norm (hRow x) (hDom' x)).trans_eq (by
        dsimp only [w,C]
        rw [integral_const_mul,mul_comm])))
  obtain ⟨J,hJ,hExp⟩ := exists_rareRoughProfile_exp_row_integral_le (show 0 < 2*γ by positivity)
  have hWeight : Integrable (fun x ↦ (w x)^2) := by
    have hh := ((hExp (η := 1) zero_lt_one 0).1.const_mul ((C*A)^2))
    refine hh.congr (.of_forall fun x ↦ ?_)
    dsimp only [w,D]
    rw [dist_zero_left,div_one,← mul_assoc,mul_pow (C*A),← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have ha₂ (n : ℕ) : MemLp (a n) 2 volume := by
    refine (memLp_two_iff_integrable_sq (ha n).aestronglyMeasurable).mpr (hWeight.mono'
      ((ha n).pow_const 2).aestronglyMeasurable (.of_forall fun x ↦ ?_))
    have h := pow_le_pow_left₀ (norm_nonneg _) (hAn n x) 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [Real.norm_eq_abs,sq_abs] using h
  have hb₂ : MemLp b 2 volume := by
    refine (memLp_two_iff_integrable_sq hb.aestronglyMeasurable).mpr
      (hWeight.mono' (hb.pow_const 2).aestronglyMeasurable (.of_forall fun x ↦ ?_))
    have h := pow_le_pow_left₀ (norm_nonneg _) (hBn x) 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [Real.norm_eq_abs,sq_abs] using h
  let u (n : ℕ) : EuclideanRealL2 := (ha₂ n).toLp (a n)
  let v : EuclideanRealL2 := hb₂.toLp b
  refine ⟨u,v,fun n ↦ (ha₂ n).coeFn_toLp,hb₂.coeFn_toLp,?_⟩
  have hP (x : Coordinates 4) : Tendsto (fun n ↦ a n x) atTop (𝓝 (b x)) := by
    have h := tendsto_integral_filter_of_dominated_convergence (fun y ↦ D x*|f y|)
      (.of_forall fun n ↦ (hI n x).aestronglyMeasurable) (.of_forall fun n ↦ .of_forall (hDom n x))
      (hRow x) (.of_forall fun y ↦ (hLimit x y).mul_const (f y:ℂ))
    exact Complex.continuous_re.continuousAt.tendsto.comp h
  have hSq : Tendsto (fun n ↦ ∫ x,(a n x-b x)^2) atTop (𝓝 0) := by
    have hh := tendsto_integral_filter_of_dominated_convergence (fun x ↦ 4*(w x)^2)
      (.of_forall fun n ↦ ((ha n).sub hb |>.pow_const 2).aestronglyMeasurable)
      (.of_forall fun n ↦ .of_forall fun x ↦ by
        have h := (norm_sub_le (a n x) (b x)).trans (add_le_add (hAn n x) (hBn x))
        have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
        rw [Real.norm_eq_abs,sq_abs] at hh
        exact (by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hh.trans_eq (by ring)))
      (hWeight.const_mul 4) (.of_forall fun x ↦ by
        have hConst : Tendsto (fun _ : ℕ ↦ b x) atTop (𝓝 (b x)) := tendsto_const_nhds
        simpa only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)] using ((hP x).sub hConst).pow 2)
    simpa only [integral_zero] using hh
  have hNorm (n : ℕ) : ‖u n-v‖^2 = ∫ x,(a n x-b x)^2 := by
    rw [← rareL2_integral_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (u n) v,(ha₂ n).coeFn_toLp,hb₂.coeFn_toLp] with x h₁ h₂ h₃
    change ((u n-v) x)^2 = _
    rw [h₁,Pi.sub_apply,h₂,h₃]
  have hDist : Tendsto (fun n ↦ dist (u n) v) atTop (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
    rw [Real.sqrt_zero] at hh
    refine hh.congr fun n ↦ ?_
    change Real.sqrt (∫ x,(a n x-b x)^2) = dist (u n) v
    rw [← hNorm,Real.sqrt_sq (norm_nonneg _),dist_eq_norm]
  exact tendsto_iff_dist_tendsto_zero.mpr hDist

end FixedMass
