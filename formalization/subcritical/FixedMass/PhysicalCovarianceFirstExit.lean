import FixedMass.CovarianceFirstExit
import FixedMass.PhysicalTerminalCovarianceBudget
import FixedMass.PhysicalCouplingLogRates

/-! Closing the finite physical covariance band using an error estimate
that is valid up to the first exit. -/

open Filter Function Set
open scoped Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 2300000 in
theorem eventually_physicalCovariance_no_first_exit {strength c B C : ℝ}
    (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (hc : 0 < c)
    (hB : (discriminant strength)⁻¹ < B) (hC : 0 ≤ C) (k : ℕ) :
    ∀ᶠ ε in cutoffFilter,
    let L := logCutoff ε
    let g := coupling strength ε
    let S := terminalPhysicalClock c ε
    let E := C*covarianceClockErrorRate strength k L (terminalPhysicalRadius ε)
    let M := B*g^2
    let d := ((B-(discriminant strength)⁻¹)/3)*g^2
    ∀ {n : ℕ} (a b : ℕ → ℝ) (F : ℕ → ℝ → ℂ),
      (∀ j ≤ n, ContinuousOn (F j) (Icc (a j) (b j))) →
      (∀ j ≤ n, 0 ≤ a j ∧ a j ≤ b j ∧ b j ≤ S) →
      a 0 = 0 →
      ‖F 0 (a 0)-(covarianceClockReference strength L 0 : ℂ)‖ ≤ E →
      (∀ j < n, ‖F (j+1) (a (j+1))-F j (b j)‖ ≤ d) →
      (∀ j ≤ n, (∀ i < j, ∀ s ∈ Icc (a i) (b i), ‖F i s‖ ≤ M) →
        ∀ T ∈ Icc (a j) (b j), (∀ s ∈ Icc (a j) T, ‖F j s‖ ≤ M) →
        ‖F j T-(covarianceClockReference strength L T : ℂ)‖ ≤ E*Real.exp ((2*rgCoefficient*M)*T)) →
      ∀ j ≤ n, ∀ T ∈ Icc (a j) (b j), ‖F j T‖ < M-d := by
  let Δ := discriminant strength
  let d₀ := ((B-Δ⁻¹)/3)*strength^2
  have hΔ : 0 < Δ := discriminant_pos hStrength hCrit
  have hd₀ : 0 < d₀ := mul_pos (div_pos (sub_pos.mpr hB) (by norm_num)) (sq_pos_of_pos hStrength)
  have hB₀ : 0 ≤ B := (inv_nonneg.mpr hΔ.le).trans hB.le
  have hκ : 0 ≤ rgCoefficient := by
    rw [rgCoefficient_eq_heatContraction]
    exact mul_nonneg (by norm_num) heatContractionConstant_pos.le
  let e := Real.exp (2*rgCoefficient*B*strength^2)
  have he : 1 ≤ e := Real.one_le_exp_iff.mpr (by positivity)
  have hErr := (tendsto_covarianceClockErrorRate_normalized strength k logCutoff terminalPhysicalRadius
    tendsto_logCutoff_atTop tendsto_terminalPhysicalRadius_zero).const_mul (C*e)
  rw [mul_zero] at hErr
  filter_upwards [hErr.eventually (Iio_mem_nhds hd₀),eventually_terminalPhysicalClock_mem hc,
    tendsto_logCutoff_atTop.eventually_ge_atTop (1:ℝ)] with ε hErr' hS hL
  intro L g S E M d n a b F hCont hClock ha₀ hInit hJump hPrefix
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hg : 0 ≤ g := div_nonneg hStrength.le (Real.sqrt_nonneg _)
  have hgSq : g^2 = strength^2/L := by
    change (strength/Real.sqrt L)^2 = _
    rw [div_pow,Real.sq_sqrt hL₀.le]
  have hd : 0 ≤ d := mul_nonneg (div_nonneg (sub_nonneg.mpr hB.le) (by norm_num)) (sq_nonneg _)
  have hd' : d = d₀/L := by dsimp only [d,d₀,Δ]; rw [hgSq]; ring
  have hM : 0 ≤ M := mul_nonneg hB₀ (sq_nonneg _)
  have hE : 0 ≤ E := by
    have hLog : 0 ≤ 1+Real.log L := add_nonneg zero_le_one (Real.log_nonneg hL)
    have hCoupling : 0 ≤ strength*L^(-1/2:ℝ) := mul_nonneg hStrength.le (Real.rpow_nonneg hL₀.le _)
    dsimp only [E,covarianceClockErrorRate]
    positivity
  have hSmall : E*e < d := by
    rw [hd',lt_div_iff₀ hL₀]
    have heq : E*e*L = (C*e)*
        (logCutoff ε*covarianceClockErrorRate strength k (logCutoff ε) (terminalPhysicalRadius ε)) := by
      dsimp only [E,L]
      ring
    rw [heq]
    exact hErr'
  have hBound (s : ℝ) (hs : s ∈ Icc 0 S) : ‖covarianceClockReference strength L s‖ ≤ Δ⁻¹*g^2 := by
    obtain ⟨hQ₀,hQ⟩ := covarianceClockReference_bounds hStrength hCrit hL₀ (hs.2.trans hS.2)
    rw [Real.norm_of_nonneg hQ₀,hgSq]
    exact hQ.trans_eq (by dsimp only [Δ]; ring)
  have hImp (j : ℕ) (s : ℝ) (hs : s ∈ Icc 0 S)
      (hZ : ‖F j s-(covarianceClockReference strength L s : ℂ)‖ ≤ E*e) :
      ‖F j s‖ < M-d := by
    have hVal := (norm_add_le (F j s-(covarianceClockReference strength L s : ℂ))
      (covarianceClockReference strength L s : ℂ))
    rw [sub_add_cancel] at hVal
    have hQ : ‖(covarianceClockReference strength L s : ℂ)‖ ≤ Δ⁻¹*g^2 := by
      simpa only [Complex.norm_real] using hBound s hs
    refine hVal.trans_lt ((add_lt_add_of_lt_of_le (hZ.trans_lt hSmall) hQ).trans_le ?_)
    dsimp only [M,d,Δ]
    have hh := mul_nonneg (sub_nonneg.mpr hB.le) (sq_nonneg g)
    nlinarith only [hh]
  have hStart : ‖F 0 (a 0)‖ < M := by
    rw [ha₀] at hInit ⊢
    exact (hImp 0 0 ⟨le_rfl,hS.1⟩ (hInit.trans (le_mul_of_one_le_right hE he))).trans_le (sub_le_self _ hd)
  refine strict_band_on_finite_clock a b (fun j s ↦ ‖F j s‖) hd
    (fun j hj ↦ (hCont j hj).norm) (fun j hj ↦ (hClock j hj).2.1) hStart ?_ ?_
  · intro j hj
    have h := (norm_add_le (F (j+1) (a (j+1))-F j (b j)) (F j (b j)))
    rw [sub_add_cancel] at h
    exact (h.trans (add_le_add_right (hJump j hj) _)).trans_eq (add_comm _ _)
  · intro j hj hPast T hT hNow
    have hs : T ∈ Icc 0 S := ⟨(hClock j hj).1.trans hT.1,hT.2.trans (hClock j hj).2.2⟩
    have hClockM : M*T ≤ B*strength^2 := by
      have h := mul_le_mul_of_nonneg_left (hs.2.trans hS.2) hM
      change M*T ≤ M*L at h
      exact h.trans_eq (by dsimp only [M]; rw [hgSq]; field_simp [hL₀.ne'])
    have hExp : Real.exp ((2*rgCoefficient*M)*T) ≤ e := by
      apply Real.exp_le_exp.mpr
      exact (by ring : 2*rgCoefficient*M*T = (2*rgCoefficient)*(M*T)).le.trans
        ((mul_le_mul_of_nonneg_left hClockM (by positivity)).trans_eq (by ring))
    exact hImp j T hs ((hPrefix j hj hPast T hT hNow).trans (mul_le_mul_of_nonneg_left hExp hE))

end FixedMass
