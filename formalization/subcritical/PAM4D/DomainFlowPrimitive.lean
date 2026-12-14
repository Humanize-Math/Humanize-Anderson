import PAM4D.DomainResolventCommutation
import PAM4D.OperatorLaplacePrimitive

/-! The exact time-domain primitive identity follows from the
common-domain Laplace inverse, by Fourier uniqueness. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Interval Topology

noncomputable section

namespace PAM4D

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 650000 in
theorem causalFlow_domain_primitive {D : Submodule ℂ H} (A : D →ₗ[ℂ] H)
    (T : ℝ → H →L[ℂ] H) (a : ℝ) (ha : 0 < a)
    (hTI : ∀ m : ℂ, a ≤ m.re → IntegrableOn (fun s : ℝ => Complex.exp (-m*s) • T s) (Ioi 0))
    (hTc : ∀ {t : ℝ}, 0 < t → ContinuousAt T t)
    (hLocal : ∀ f : H, ∀ b c : ℝ, IntervalIntegrable (fun s => T s f) volume b c)
    (hInv : ∀ m : ℂ, a ≤ m.re →
      ∃ R : H →ₗ[ℂ] D,
        (∀ f, (R f : H) = operatorLaplace m T f) ∧
        (∀ u, R (shiftedDomainOperator A m u) = u))
    (u : D) {t : ℝ} (ht : 0 < t) :
    T t (u : H) = (u : H) - ∫ s in (0)..t, T s (A u) := by
  let F (s : ℝ) := T s (u : H)
  let Z (s : ℝ) := T s (A u)
  let G (s : ℝ) := (u : H) - ∫ r in (0)..s, Z r
  let W (m : ℂ) (s : ℝ) := Complex.exp (-m * (s : ℂ))
  have hFI (m : ℂ) (hm : a ≤ m.re) (f : H) :
      IntegrableOn (fun s : ℝ => W m s • T s f) (Ioi 0) := by
    have h := (ContinuousLinearMap.apply ℂ H f).integrable_comp (hTI m hm)
    simpa only [W, ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply] using h
  have hLapVec (m : ℂ) (hm : a ≤ m.re) (f : H) :
      (∫ s : ℝ in Ioi 0, W m s • T s f) = operatorLaplace m T f := by
    have h := (ContinuousLinearMap.apply ℂ H f).integral_comp_comm (hTI m hm)
    simpa only [W, operatorLaplace, ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply] using h
  have hC (m : ℂ) (hm : a ≤ m.re) :
      IntegrableOn (fun s : ℝ => W m s • (u : H)) (Ioi 0) ∧
        (∫ s : ℝ in Ioi 0, W m s • (u : H)) = m⁻¹ • (u : H) := by
    let L := (ContinuousLinearMap.id ℂ ℂ).smulRight (u : H)
    have hWI : IntegrableOn (W m) (Ioi 0) :=
      integrableOn_exp_mul_complex_Ioi (by simpa using ha.trans_le hm) 0
    have hEq : (∫ s in Ioi (0 : ℝ), W m s) = m⁻¹ := by
      change (∫ s : ℝ in Ioi 0, Complex.exp (-m*s)) = _
      rw [integral_exp_mul_complex_Ioi (by simpa using ha.trans_le hm) 0]
      simp
    exact ⟨L.integrable_comp hWI, (L.integral_comp_comm hWI).trans (congrArg L hEq)⟩
  have hGI (m : ℂ) (hm : a ≤ m.re) :
      IntegrableOn (fun s : ℝ => W m s • G s) (Ioi 0) := by
    have h := causalBochnerLaplace_primitive m (ha.trans_le hm) Z (hFI m hm (A u))
    simpa only [G, W, smul_sub] using (hC m hm).1.sub h.1
  have hc : Continuous G := continuous_const.sub (intervalIntegral.continuous_primitive (hLocal (A u)) 0)
  have hcF : ContinuousAt F t := (ContinuousLinearMap.apply ℂ H (u : H)).continuous.continuousAt.comp (hTc ht)
  have hA : a ≤ (a : ℂ).re := by simp
  change F t = G t
  apply causalBochnerLaplace_eq_at_of_eq_line F G a (hFI _ hA _) (hGI _ hA) _ ht hcF hc.continuousAt
  intro τ
  let m := (a : ℂ) + τ * Complex.I
  have hm : a ≤ m.re := by simp [m, Complex.mul_re]
  obtain ⟨R,hR,hL⟩ := hInv m hm
  have hShift : operatorLaplace m T (A u + m • (u : H)) = (u : H) := by
    rw [← hR]
    exact congrArg Subtype.val (hL u)
  have hAlg : (u : H) - operatorLaplace m T (A u) = m • operatorLaplace m T (u : H) := by
    rw [map_add, map_smul] at hShift
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact hShift.symm)
  have hNe : m ≠ 0 := by
    intro h
    have := ha.trans_le hm
    rw [h, Complex.zero_re] at this
    linarith
  change (∫ s : ℝ in Ioi 0, W m s • F s) = ∫ s : ℝ in Ioi 0, W m s • G s
  calc
    _ = operatorLaplace m T (u : H) := hLapVec m hm _
    _ = m⁻¹ • ((u : H) - operatorLaplace m T (A u)) := by
      rw [hAlg, smul_smul, inv_mul_cancel₀ hNe, one_smul]
    _ = _ := by
      simp only [G, smul_sub]
      have h := causalBochnerLaplace_primitive m (ha.trans_le hm) Z (hFI m hm (A u))
      rw [integral_sub (hC m hm).1 h.1, (hC m hm).2, h.2]
      change m⁻¹ • (u : H) - m⁻¹ • operatorLaplace m T (A u) =
        m⁻¹ • (u : H) - m⁻¹ • (∫ t in Ioi (0 : ℝ), W m t • T t (A u))
      rw [hLapVec m hm (A u)]

end PAM4D
