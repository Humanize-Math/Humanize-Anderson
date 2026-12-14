import FixedMass.PhysicalCoupledGeometricRateScalars

/-! Apply the numerical Poisson error budget to the manuscript
parameters with a diluted current draw. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass NNReal Topology

namespace FixedMass
noncomputable section

theorem inv_radius_pow_le_of_microscopic_floor {ε c r : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hr : c*ε ≤ r) (k : ℕ) :
    r⁻¹^k ≤ c⁻¹^k*Real.exp ((k : ℝ)*logCutoff ε) := by
  have hLo : 0 < c*ε := mul_pos hc hε
  have hInv := inv_anti₀ hLo hr
  rw [← exp_neg_logCutoff hε,mul_inv,← Real.exp_neg,neg_neg] at hInv
  calc
    _ ≤ (c⁻¹*Real.exp (logCutoff ε))^k :=
      pow_le_pow_left₀ (inv_nonneg.mpr (hLo.trans_le hr).le) hInv _
    _ = _ := by rw [mul_pow,← Real.exp_nat_mul]

set_option maxHeartbeats 3200000 in
theorem eventually_geometric_physicalPoisson_nonreference
    {strength c δ A vMin vMax N₀ T₀ T K F : ℝ}
    (hStrength : 0 < strength) (hc : 0 < c) (hδ : 0 < δ) (hA : 12 ≤ A)
    (hVmin : 0 < vMin) (hVmax : 0 < vMax) (hN₀ : 0 ≤ N₀) (hT₀ : 0 ≤ T₀)
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hF : 0 ≤ F) :
    ∀ᶠ ε : ℝ in cutoffFilter,
    ∀ {n : ℕ} (q : Fin (n+1) → ScreeningRadius) (w : ℝ≥0),
      let r := (q (Fin.last n)).radius
      let L := logCutoff ε
      let g := coupling strength ε
      let rate := physicalPrefixDilutedRate q L w
      let N := N₀*L^7
      let Q₀ := (8+32*Real.exp 2)/δ
      let Q₁ := 8*(A*L)^2/δ
      let score := L/vMin+Q₀+Q₁*(2*N)
      let moment := 3 * ((8 * Real.exp (vMax/2)) / vMin^2 +
        Q₀^2 + Q₁^2 * (9*(((n+1 : ℕ) : ℝ)*∑ i, ((rate i : ℝ)^2+rate i))))
      let transfer := localTransferConstant 2 K*(r^2)⁻¹/(g^2)
      let ref := (((g^2)^2)⁻¹+r^4)*F
      let clip := 2*Real.exp (-A*L)
      let tail := 2*Real.exp (-(L^2/(2*vMax)))+2*(T₀*Real.exp (-(L^2/2)))
      let dropped := (32*Real.exp 2/δ)*Real.exp (-A*L)
      let total := ∑ i, (rate i : ℝ)
      0 < ε → r ≤ 1 → (∀ i, c*ε ≤ (q i).radius) → w ≤ 1 → ((n+1 : ℕ) : ℝ) ≤ T*L →
      L^2*r⁻¹^4*((8+4*score)*clip+4*Real.exp (-10*L)*score+
        (4*Real.exp (-10*L)+20*L*transfer*ref+4)*(Real.sqrt tail*Real.sqrt moment)+24*dropped*total) ≤
      Real.exp (-L) := by
  let D := c⁻¹^4
  let H := vMin⁻¹+(8+32*Real.exp 2)/δ+(8*A^2/δ)*(2*N₀)
  let M := 3*((8*Real.exp (vMax/2))/vMin^2+((8+32*Real.exp 2)/δ)^2+
        (8*A^2/δ)^2*(9*(T^2*(D^2+D))))
  let J := localTransferConstant 2 K*c⁻¹^2/strength^2
  let U := ((strength^2)⁻¹^2+1)*F
  let E := 32*Real.exp 2/δ
  let S := T*D
  let β := min (2*vMax)⁻¹ (1/2)
  have hD : 0 ≤ D := by unfold D; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hJ : 0 ≤ J := by unfold J localTransferConstant; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hS : 0 ≤ S := by unfold S; positivity
  have hβ : 0 < β := by unfold β; positivity
  have hErr := tendsto_logCutoff_atTop.eventually
    (eventually_physicalPoisson_nonreference_terms_le hD hH hM hJ hU
      (show (0 : ℝ) ≤ 2 by norm_num) (show 0 ≤ 2+2*T₀ by positivity) hE hS hβ hA)
  filter_upwards [hErr,tendsto_logCutoff_atTop.eventually_ge_atTop (1 : ℝ)] with ε hErr' hL
  intro n q w r L g rate N Q₀ Q₁ score moment transfer ref clip tail dropped total hε hr₁ hFine hw hLen
  have hr : 0 < r := (q (Fin.last n)).radius_pos
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hMicro : c*ε ≤ r := hFine (Fin.last n)
  have hInv₂ := inv_radius_pow_le_of_microscopic_floor hε hc hMicro 2
  have hInv₄ := inv_radius_pow_le_of_microscopic_floor hε hc hMicro 4
  have hRate : ∀ i, (rate i : ℝ) ≤ D*L^2*Real.exp (4*L) := fun i ↦
    (physicalPrefixDilutedRate_le q w hw (mul_pos hc hε) hFine i).trans (by
      have h := inv_radius_pow_le_of_microscopic_floor hε hc (le_rfl : c*ε ≤ c*ε) 4
      refine (mul_le_mul_of_nonneg_left h (sq_nonneg L)).trans_eq ?_
      norm_num only [Nat.cast_ofNat]
      unfold D L
      ring)
  have hR : L^2*r⁻¹^4 ≤ D*L^2*Real.exp (4*L) := by
    refine (mul_le_mul_of_nonneg_left hInv₄ (sq_nonneg L)).trans_eq ?_
    norm_num only [Nat.cast_ofNat]
    unfold D L
    ring
  have hScore : score ≤ H*L^9 := countScore_polynomial_bound hL hVmin hδ hN₀
  have hMom : moment ≤ M*L^10*Real.exp (8*L) := by
    have h := sum_dilutedRates_sq_bound rate hL hT hD hLen hRate
    unfold moment
    refine (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 9)) (sq_nonneg Q₁)) _) (by norm_num : (0 : ℝ) ≤ 3)).trans ?_
    exact countScore_second_moment_bound hL hVmin hδ hT hD
  have hTransfer : transfer ≤ J*L*Real.exp (2*L) := by
    have hC : 0 ≤ localTransferConstant 2 K := by unfold localTransferConstant; positivity
    have hInv₂' : (r^2)⁻¹ ≤ c⁻¹^2*Real.exp (2*L) := by
      rw [← inv_pow]
      norm_num only [Nat.cast_ofNat] at hInv₂
      exact hInv₂
    unfold transfer J g
    rw [coupling_sq_eq_of_logCutoff_nonneg hL₀,div_div_eq_mul_div]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hInv₂' hC) hL₀) (sq_nonneg strength)).trans_eq ?_
    ring
  have hRef : ref ≤ U*L^2 := by
    have hR₄ : r^4 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hr.le hr₁ 4
    have h := physicalPoisson_coupling_inverse_sq_le (strength := strength) hL
    unfold ref U g
    refine (mul_le_mul_of_nonneg_right ((add_le_add_left hR₄ _).trans h) hF).trans_eq ?_
    ring
  have hTail : tail ≤ (2+2*T₀)*Real.exp (-(β*L^2)) := coupledPoisson_exceptional_tail_bound hVmax hT₀
  have hTotal : total ≤ S*L^3*Real.exp (4*L) := sum_dilutedRates_bound rate hL hT hD hLen hRate
  exact hErr' (by positivity) (by unfold score N Q₀ Q₁; positivity)
    (by unfold moment Q₀ Q₁; positivity) (by unfold transfer localTransferConstant; positivity)
    (by unfold ref; positivity) (by unfold clip; positivity) (by unfold tail; positivity)
    (by unfold dropped; positivity) (by unfold total; positivity)
    hR hScore hMom hTransfer hRef le_rfl hTail le_rfl hTotal

end
end FixedMass
