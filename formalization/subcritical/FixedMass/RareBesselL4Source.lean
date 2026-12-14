import FixedMass.RareBesselDuality
import FixedMass.RareExactFormEnergy

/-! Bessel convolution of the L² part of the source lies in H¹ and in L⁴.
The L⁴ conclusion uses the same Talenti inequality cited in the paper. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 650000
set_option maxRecDepth 3000

theorem hasWeakNegativeLaplacian4_bessel_L2 {F : Coordinates 4 → ℝ} (hF : MemLp F 2 volume) :
    hasWeakNegativeLaplacian4 (rareBesselConvolution F) (fun x => F x-rareBesselConvolution F x) := by
  intro k
  let v := rareBesselConvolution F
  have hv := rareBesselConvolution_memLp_two hF
  have hk : MemLp k.value 2 volume := k.smooth.continuous.memLp_of_hasCompactSupport k.compact
  have hg := rareBesselConvolution_test_memLp_two k.smooth.continuous k.compact
  have hgΔ := rareBesselConvolution_test_memLp_two k.continuous_negativeLaplacian k.hasCompactSupport_negativeLaplacian
  have hPair := rareBesselConvolution_compact_test_pairing_two hF k
  have hLap := rareBesselConvolution_compact_test_pairing_two hF k.laplacianTest
  change (∫ x,v x*k.negativeLaplacian x) = ∫ x,F x*rareBesselConvolution k.negativeLaplacian x at hLap
  have hEq : (∫ x,F x*rareBesselConvolution k.value x)+(∫ x,F x*rareBesselConvolution k.negativeLaplacian x) =
      ∫ x,F x*k.value x := by
    have hFg : Integrable (fun x => F x*rareBesselConvolution k.value x) := hF.integrable_mul hg
    have hFgΔ : Integrable (fun x => F x*rareBesselConvolution k.negativeLaplacian x) := hF.integrable_mul hgΔ
    rw [← integral_add hFg hFgΔ]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    change F x*rareBesselConvolution k.value x+F x*rareBesselConvolution k.negativeLaplacian x = F x*k.value x
    rw [← mul_add,← rareStrongNegLaplacian_eq_test k,
      ← rareStrongNegLaplacian_rareBesselConvolution k.smooth k.compact,rareBesselConvolution_test_resolves]
  have hF' : Integrable (fun x => F x*k.value x) := hF.integrable_mul hk
  have hv' : Integrable (fun x => v x*k.value x) := hv.integrable_mul hk
  change (∫ x,v x*k.negativeLaplacian x) = ∫ x,(F x-v x)*k.value x
  simp_rw [sub_mul,integral_sub hF' hv']
  change (∫ x,v x*k.negativeLaplacian x) = (∫ x,F x*k.value x)-(∫ x,v x*k.value x)
  linarith only [hEq,hPair,hLap]

theorem exists_hasWeakGradient4_of_L2_weakNegativeLaplacian
    (u F : EuclideanRealL2) (hEq : hasWeakNegativeLaplacian4 u F) :
    ∃ du : Fin 4 → EuclideanRealL2, hasWeakGradient4 u (fun i => du i) ∧
      gradientEnergy4 (fun i => du i) ≤ ∫ x,F x*u x := by
  let z : Coordinates 4 → ℝ := 0
  have hz : MemLp z 2 volume := MemLp.zero
  have hzU : Integrable (fun x => z x*u x) := by simp [z]
  have hEq' : hasWeakNegativeLaplacian4 u (fun x => F x+rareFormFirstSource z z 0 u x) := by
    simpa only [rareFormFirstSource,z,Pi.zero_apply,zero_mul,sub_zero,add_zero] using hEq
  let v (n : ℕ) := rareFormTruncateL2 (n : ℝ) (Nat.cast_nonneg n) u
  have hv := tendsto_rareFormTruncateL2_atTop u
  have hTrunc (n : ℕ) : ∃ dv : Fin 4 → EuclideanRealL2,
      hasWeakGradient4 (v n) (fun i => dv i) ∧
      gradientEnergy4 (fun i => dv i) ≤ ∫ x,v n x*F x := by
    obtain ⟨dv,hD,hEn⟩ := rare_fixed_truncations_of_weakEquation u F z z hz hzU hEq'
      (n : ℝ) (Nat.cast_nonneg n)
    refine ⟨dv,hD,(?_ : gradientEnergy4 (fun i => dv i) ≤
      ∫ x,F x*rareFormTruncate (n : ℝ) (u x)).trans_eq ?_⟩
    · simpa only [zero_mul,zero_add,z,Pi.zero_apply,integral_zero,add_zero] using hEn
    · apply integral_congr_ae
      filter_upwards [rareFormTruncateL2_coe (n : ℝ) (Nat.cast_nonneg n) u] with x hx
      change F x*rareFormTruncate (n : ℝ) (u x) = v n x*F x
      rw [show v n x = rareFormTruncate (n : ℝ) (u x) from hx,mul_comm]
  choose dv hD hEn using hTrunc
  have hLim := tendsto_integral_fixedTest_mul_L2 v u hv F (Lp.memLp F)
  have hEn' (n : ℕ) : (∑ i, ‖dv n i‖^2) ≤ ∫ x,v n x*F x := by
    simpa only [gradientEnergy4,rareL2_integral_sq] using hEn n
  obtain ⟨du,hWeak,hBound⟩ := hasWeakGradient4_of_L2_limit_energy_bound v u hv dv hD _ _ hLim (.of_forall hEn')
  exact ⟨du,hWeak,hBound.trans_eq (integral_congr_ae (.of_forall fun _ => mul_comm _ _))⟩

theorem rareBesselConvolution_memLp_four_of_two
    (hSobolev : TalentiSharpSobolev4) {F : Coordinates 4 → ℝ} (hF : MemLp F 2 volume) :
    MemLp (rareBesselConvolution F) 4 volume := by
  let v := rareBesselConvolution F
  have hv := rareBesselConvolution_memLp_two hF
  let V : EuclideanRealL2 := hv.toLp v
  have hG : MemLp (fun x => F x-v x) 2 volume := hF.sub hv
  let G : EuclideanRealL2 := hG.toLp (fun x => F x-v x)
  have hWeak : hasWeakNegativeLaplacian4 V G := by
    intro k
    calc
      (∫ x,V x*k.negativeLaplacian x) = ∫ x,v x*k.negativeLaplacian x :=
        integral_congr_ae (hv.coeFn_toLp.mono fun x hx => congrArg (· * k.negativeLaplacian x) hx)
      _ = ∫ x,(F x-v x)*k.value x := hasWeakNegativeLaplacian4_bessel_L2 hF k
      _ = ∫ x,G x*k.value x :=
        integral_congr_ae (hG.coeFn_toLp.mono fun x hx => congrArg (· * k.value x) hx.symm)
  obtain ⟨dv,hgrad,_⟩ := exists_hasWeakGradient4_of_L2_weakNegativeLaplacian V G hWeak
  exact ((hSobolev V (fun i => dv i) (Lp.memLp V) (fun i => Lp.memLp (dv i)) hgrad).1).ae_eq hv.coeFn_toLp

end FixedMass
