import PAM4D.TorusDysonPositive
import PAM4D.LaplaceInversion

/-! The exact torus Dyson kernel on the physical right half-plane,
using positivity to reach the manuscript's inversion line. -/

open Filter Function MeasureTheory Set VectorFourier
open scoped BigOperators ENNReal ContinuousMap FourierTransform InnerProductSpace

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
variable (U : C(PAMTorus L, ℂ)) {M : ℝ} (hM : 0 ≤ M) (hUM : ∀ x, ‖U x‖ ≤ M)
variable (hPos : ∀ u : torusFreeDomain L,
    0 ≤ (⟪(u : PhysicalTorusL2 L), compactTorusDysonShiftedGenerator U 0 u⟫_ℂ).re)

include hPos

theorem compactTorusDysonLaplace_integrable_of_positive (m : ℂ) (hm : 0 < m.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-m*t) •
      compactTorusDysonOperatorPositive U.continuous.measurable hM hUM t) (Ioi 0) := by
  let T (t : ℝ) := compactTorusDysonOperatorPositive U.continuous.measurable hM hUM t
  have hSm₀ : StronglyMeasurable (fun t : ℝ => Complex.exp (-m*t)) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).stronglyMeasurable
  have hSm := hSm₀.smul (compactTorusDysonOperatorPositive_stronglyMeasurable U.continuous.measurable hM hUM)
  have hExp : IntegrableOn (fun t : ℝ => Real.exp ((-m.re)*t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hm) 0
  refine hExp.mono' (f := fun t : ℝ => Complex.exp (-m*t) • T t) hSm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
    with t ht
  have ht₀ : 0 < t := ht
  calc
    _ ≤ ‖Complex.exp (-m*(t : ℂ))‖ * ‖T t‖ := norm_smul_le _ _
    _ ≤ ‖Complex.exp (-m*(t : ℂ))‖ * 1 := by
      change ‖Complex.exp (-m*(t : ℂ))‖ *
        ‖compactTorusDysonOperatorPositive U.continuous.measurable hM hUM t‖ ≤ _
      rw [compactTorusDysonOperatorPositive, dif_pos ht₀]
      exact mul_le_mul_of_nonneg_left (compactTorusDysonOperator_contracts_of_positive U hM hUM hPos ht₀)
        (norm_nonneg _)
    _ = _ := by simp [Complex.norm_exp, Complex.mul_re]

set_option maxHeartbeats 650000 in
theorem compactTorusDysonLaplace_inverse_of_positive (m : ℂ) (hm : 0 < m.re) :
    ∃ R : PhysicalTorusL2 L →ₗ[ℂ] torusFreeDomain L,
      (∀ f, (R f : PhysicalTorusL2 L) = compactTorusDysonLaplace U hM hUM m f) ∧
      (∀ f, compactTorusDysonShiftedGenerator U m (R f) = f) ∧
      (∀ u, R (compactTorusDysonShiftedGenerator U m u) = u) := by
  let T (s : ℝ) := compactTorusDysonOperatorPositive U.continuous.measurable hM hUM s
  let V := torusMultiplication U
  have hD (t : ℝ) (ht : 0 < t) : T t =
      torusFreeHeatPositive L t + ∫ s in Ioo (0 : ℝ) t,
        torusFreeHeatPositive L (t-s) * (V * T s) := by
    change compactTorusDysonOperatorPositive U.continuous.measurable hM hUM t = _
    rw [compactTorusDysonOperatorPositive, dif_pos ht, compactTorusDysonOperator_duhamel U hM hUM ht]
    simp only [T, V, mul_assoc]
  have h := operatorLaplace_duhamel m V T (fun t => torusFreeHeatPositive L t)
    (compactTorusDysonLaplace_integrable_of_positive U hM hUM hPos m hm)
    (torusFreeHeatLaplace_integrable (L := L) m hm) hD
  have hP : operatorLaplace m (fun t => torusFreeHeatPositive L t) = torusFreeResolvent m hm :=
    torusFreeHeatLaplace_eq_resolvent (L := L) m hm
  rw [hP] at h
  let S := compactTorusDysonLaplace U hM hUM m
  let G := torusFreeResolvent (L := L) m hm
  let A := compactTorusDysonShiftedGenerator U m
  let R := (torusFreeResolventDomain (L := L) m hm).comp (1 + V * S).toLinearMap
  have hSf (f : PhysicalTorusL2 L) : S f = G (f + V (S f)) := by
    have h' := congrArg (fun J : PhysicalTorusOperator L => J f) h
    simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply, map_add] using h'
  have hR (f : PhysicalTorusL2 L) : (R f : PhysicalTorusL2 L) = S f := (hSf f).symm
  have hRight (f : PhysicalTorusL2 L) : A (R f) = f := by
    change (torusFreeGenerator L (torusFreeResolventDomain m hm (f + V (S f))) +
      (m - 1) • G (f + V (S f))) - V (G (f + V (S f))) = f
    rw [torusFreeGenerator_resolvent, ← hSf, add_sub_cancel_right]
  have hInj : Injective A := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro u hu
    have hZero : A u = 0 := hu
    change compactTorusDysonShiftedGenerator U m u = 0 at hZero
    rw [compactTorusDysonShiftedGenerator_eq_shift, shiftedDomainOperator] at hZero
    change compactTorusDysonShiftedGenerator U 0 u + m • (u : PhysicalTorusL2 L) = 0 at hZero
    have hr := congrArg (fun f : PhysicalTorusL2 L => (⟪(u : PhysicalTorusL2 L), f⟫_ℂ).re) hZero
    simp only [inner_add_right, inner_smul_right, inner_zero_right, Complex.add_re,
      inner_self_eq_norm_sq_to_K] at hr
    have hr' : (⟪(u : PhysicalTorusL2 L), compactTorusDysonShiftedGenerator U 0 u⟫_ℂ).re +
        m.re * ‖(u : PhysicalTorusL2 L)‖ ^ 2 = 0 := by
      change (⟪(u : PhysicalTorusL2 L), compactTorusDysonShiftedGenerator U 0 u⟫_ℂ).re +
        (m * ((‖(u : PhysicalTorusL2 L)‖ : ℝ) : ℂ) ^ 2).re = (0 : ℂ).re at hr
      simpa only [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.zero_re] using hr
    apply Subtype.ext
    change (u : PhysicalTorusL2 L) = 0
    apply norm_eq_zero.mp
    have hProd : m.re * ‖(u : PhysicalTorusL2 L)‖ ^ 2 ≤ 0 := by linarith [hPos u]
    have hSq : ‖(u : PhysicalTorusL2 L)‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hProd hm
    nlinarith
  exact ⟨R,hR,hRight,fun u => hInj (hRight (A u))⟩

/-- In the manuscript's angular convention the line resolvent is the
Fourier transform of the actual causal, mass-one-damped operator
matrix element. -/
theorem compactTorusDyson_angularFourier_eq (f g : PhysicalTorusL2 L) (τ : ℝ) :
    let m : ℂ := 1 + τ * Complex.I
    let k (t : ℝ) := (Ioi (0 : ℝ)).indicator (fun t =>
      Complex.exp (-(t : ℂ)) *
        ⟪g, compactTorusDysonOperatorPositive U.continuous.measurable hM hUM t f⟫_ℂ) t
    angularFourier k τ = ⟪g, compactTorusDysonLaplace U hM hUM m f⟫_ℂ := by
  intro m k
  let T (t : ℝ) := compactTorusDysonOperatorPositive U.continuous.measurable hM hUM t
  let J := (innerSL ℂ g).comp (ContinuousLinearMap.apply ℂ (PhysicalTorusL2 L) f)
  have hm : 0 < m.re := by simp [m, Complex.mul_re]
  rw [angularFourier_integral]
  change _ = J (operatorLaplace m T)
  rw [operatorLaplace, ← J.integral_comp_comm (compactTorusDysonLaplace_integrable_of_positive U hM hUM hPos m hm)]
  have hEq : (fun t : ℝ => Complex.exp ((-(τ*t) : ℝ) * Complex.I) * k t) =
      (Ioi (0 : ℝ)).indicator (fun t => J (Complex.exp (-m * (t : ℂ)) • T t)) := by
    funext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · change _ * (Ioi (0 : ℝ)).indicator _ t = _
      rw [indicator_of_mem ht, indicator_of_mem ht, map_smul]
      change _ * (_ * J (T t)) = _
      rw [← mul_assoc, ← Complex.exp_add, smul_eq_mul]
      congr 2
      dsimp [m]
      push_cast
      ring
    · change _ * (Ioi (0 : ℝ)).indicator _ t = _
      rw [indicator_of_not_mem ht, indicator_of_not_mem ht, mul_zero]
  rw [hEq, integral_indicator measurableSet_Ioi]

end PAM4D
