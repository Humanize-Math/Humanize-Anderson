import FixedMass.RareExactFormEnergy

/-! In the absence of the limiting screening potential, the coercive
form inequality rules out a nonzero homogeneous weak solution. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 650000

theorem rare_unscreened_homogeneous_weak_solution_eq_zero
    (hTalenti : TalentiSharpSobolev4) (u : EuclideanRealL2) (hu₄ : MemLp (⇑u) 4 volume)
    (L : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (hL : 0 ≤ ∫ x,(L u) x*u x)
    (h : Coordinates 4 → ℝ) (hh : MemLp h 2 volume)
    {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hSmall : Real.sqrt (∫ x,(h x)^2) ≤ (1-κ)*Real.sqrt sobolevSq)
    (hEq : hasWeakNegativeLaplacian4 u (fun x => -(L u) x+h x*u x)) : u = 0 := by
  let F : EuclideanRealL2 := -L u
  let B : Coordinates 4 → ℝ := 0
  have hBu : Integrable (fun x => B x*u x) := by simp [B]
  have hF : ⇑F =ᵐ[(volume : Measure (Coordinates 4))] fun x => -(L u) x := Lp.coeFn_neg (L u)
  have hPDE : hasWeakNegativeLaplacian4 u (fun x => F x+rareFormFirstSource h B 1 u x) := by
    intro k
    rw [hEq k]
    apply integral_congr_ae
    filter_upwards [hF] with x hx
    change (-(L u) x+h x*u x)*k.value x = (F x+rareFormFirstSource h B 1 u x)*k.value x
    rw [hx]
    simp [rareFormFirstSource,B]
  obtain ⟨du,hWeak,_,hEnergy⟩ :=
    rare_form_energy_of_L4_weakEquation u F h B hh hu₄ (μ := 1) zero_lt_one
      (.of_forall fun x => by simp [B]) hBu hPDE
  have hNeg : (∫ x,F x*u x) = -(∫ x,(L u) x*u x) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hF] with x hx
    change F x*u x = -((L u) x*u x)
    rw [hx,neg_mul]
  simp only [B,Pi.zero_apply,zero_mul,integral_zero,mul_zero,add_zero,hNeg] at hEnergy
  obtain ⟨_,hSob⟩ := hTalenti u (fun i => du i) (Lp.memLp u) (fun i => Lp.memLp (du i)) hWeak
  have hCoercive := (profile_form_coercivity hκ₁ (Real.sqrt_nonneg _) hL
    hSmall (potential_pairing_abs_le hh hu₄) hSob).1
  have hGrad : gradientEnergy4 (fun i => du i) ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ hκ
    linarith only [hCoercive,hEnergy,hL]
  have hPos : 0 < Real.sqrt sobolevSq := Real.sqrt_pos.2 (by dsimp only [sobolevSq]; positivity)
  have hNorm : Real.sqrt (∫ x,(u x)^4) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (hSob.trans hGrad) hPos) (Real.sqrt_nonneg _)
  have hPoint (x : Coordinates 4) : 0 ≤ (u x)^4 := by positivity
  have hMass : (∫ x,(u x)^4) = 0 := by
    have h := Real.sq_sqrt (integral_nonneg (μ := volume) hPoint)
    rw [hNorm,zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    exact h.symm
  have hSq := memLp_sq_of_memLp_four hu₄
  have hI : Integrable (fun x => (u x)^4) := by
    simpa only [← pow_mul,show (2 : ℕ)*2=4 by decide] using
      (memLp_two_iff_integrable_sq hSq.aestronglyMeasurable).1 hSq
  have hAe := (integral_eq_zero_iff_of_nonneg_ae (.of_forall hPoint) hI).1 hMass
  apply Lp.ext
  filter_upwards [hAe,Lp.coeFn_zero ℝ 2 (volume : Measure (Coordinates 4))] with x hx hz
  change u x = (0 : EuclideanRealL2) x
  rw [hz,Pi.zero_apply]
  exact pow_eq_zero hx

end FixedMass
