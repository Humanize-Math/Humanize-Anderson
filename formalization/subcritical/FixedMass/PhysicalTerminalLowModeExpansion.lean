import FixedMass.PhysicalSmoothFourierWeights
import FixedMass.PhysicalSmoothPhaseApproximation

/-! The literal sharp low-mode source in the terminal expansion has
finite Fourier support growing to include every fixed mode. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal FixedMass InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalLowModeExpansion_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem finite_terminalLowModes {τ : ℝ} (hτ : 0 < τ) :
    ({k : Grid 4 | τ * squareSum (periodicFrequency 1 k) ≤ 1}).Finite := by
  let C := (Real.sqrt τ⁻¹)/(2*Real.pi)
  let B : ℤ := ⌈C⌉
  have hB : C ≤ (B : ℝ) := Int.le_ceil _
  apply (Set.Finite.pi' (fun _ : Fin 4 ↦ Set.finite_Icc (-B) B)).subset
  intro k hk i
  have hFreq (i : Fin 4) : periodicFrequency 1 k i = (2*Real.pi)*(k i : ℝ) := by
    simp [periodicFrequency,gridPoint]
  have hSq : (periodicFrequency 1 k i)^2 ≤ τ⁻¹ :=
    (Finset.single_le_sum (f := fun j ↦ periodicFrequency 1 k j ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)).trans (by
        rw [← one_div,le_div_iff₀ hτ,mul_comm]
        exact hk)
  have hAbs : |periodicFrequency 1 k i| ≤ Real.sqrt τ⁻¹ := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
    rw [sq_abs,Real.sq_sqrt (inv_nonneg.mpr hτ.le)]
    exact hSq
  have hK : |(k i : ℝ)| ≤ C := by
    apply (le_div_iff₀ (by positivity : 0 < 2*Real.pi)).2
    rw [mul_comm,← abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi),← abs_mul,← hFreq]
    exact hAbs
  have h : |(k i : ℝ)| ≤ (B : ℝ) := hK.trans hB
  exact ⟨by exact_mod_cast (abs_le.mp h).1, by exact_mod_cast (abs_le.mp h).2⟩

noncomputable def terminalLowModes {τ : ℝ} (hτ : 0 < τ) : Finset (Grid 4) :=
  (finite_terminalLowModes hτ).toFinset

theorem mem_terminalLowModes {τ : ℝ} (hτ : 0 < τ) (k : Grid 4) :
    k ∈ terminalLowModes hτ ↔ τ * squareSum (periodicFrequency 1 k) ≤ 1 :=
  Set.Finite.mem_toFinset _

theorem eventually_subset_terminalLowModes (s : Finset (Grid 4)) :
    ∀ᶠ ε in cutoffFilter, s ⊆ terminalLowModes (pow_pos (terminalPhysicalRadius_pos ε) 2) := by
  apply (Filter.eventually_all_finset s).2
  intro k _
  have h := (tendsto_terminalPhysicalRadius_zero.pow 2).mul_const (squareSum (periodicFrequency 1 k))
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul] at h
  exact (h.eventually_le_const (by norm_num : (0 : ℝ) < 1)).mono fun ε hε ↦
    (mem_terminalLowModes (pow_pos (terminalPhysicalRadius_pos ε) 2) k).2 hε

theorem terminalLowProjection_eq_sum {τ : ℝ} (hτ : 0 < τ) (f : UnitTorusL2) :
    terminalLowProjection τ f =
      ∑ k ∈ terminalLowModes hτ, (torusOperatorFourierBasis 1).repr f k • torusOperatorMode 1 k := by
  classical
  let E := torusOperatorFourierBasis 1
  apply E.repr.injective
  ext i
  rw [terminalLowProjection_repr]
  simp only [E,map_sum,map_smul,lp.coeFn_sum,lp.coeFn_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    ← torusOperatorFourierBasis_apply,HilbertBasis.repr_self,lp.coeFn_single,Pi.single_apply]
  by_cases hi : τ*squareSum (periodicFrequency 1 i) ≤ 1
  · rw [if_pos hi,one_mul,Finset.sum_eq_single_of_mem i ((mem_terminalLowModes hτ i).2 hi)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
  · rw [if_neg hi,zero_mul,Finset.sum_eq_zero]
    intro j hj
    have hji : i ≠ j := by
      rintro rfl
      exact hi ((mem_terminalLowModes hτ i).1 hj)
    simp [hji]

theorem bareGreen_terminalLowProjection_comm {m τ : ℝ} (hm : 0 < m) (f : UnitTorusL2) :
    bareGreen m hm (terminalLowProjection τ f) = terminalLowProjection τ (bareGreen m hm f) := by
  let E := torusOperatorFourierBasis 1
  apply E.repr.injective
  ext i
  change E.repr (bareGreen m hm (terminalLowProjection τ f)) i =
    E.repr (terminalLowProjection τ (bareGreen m hm f)) i
  simp only [E,bareGreen,torusFreeResolvent_repr,terminalLowProjection_repr]
  ring

theorem terminal_low_source_kernel_pair_eq_sum {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (V : UnitTorusOperator) (f : UnitTorusL2) :
    let c (k : Grid 4) := (torusOperatorFourierBasis 1).repr (bareGreen m hm f) k
    let u := bareGreen m hm (terminalLowProjection τ f)
    ⟪u,V u⟫_ℂ = ∑ k ∈ terminalLowModes hτ, ∑ l ∈ terminalLowModes hτ,
      (conj (c k) * c l) * torusOperatorKernelCoeff V k l := by
  intro c u
  have hu : u = ∑ k ∈ terminalLowModes hτ, c k • torusOperatorMode 1 k :=
    (bareGreen_terminalLowProjection_comm hm f).trans (terminalLowProjection_eq_sum hτ _)
  rw [hu,map_sum,sum_inner]
  apply Finset.sum_congr rfl
  intro k _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul,inner_smul_left,inner_smul_right]
  simp only [torusOperatorKernelCoeff,Complex.star_def]
  ring

theorem summable_native_green_source_modePair_envelope {m : ℝ} (hm : 0 < m) (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F (torusProjection4 1 x))) (v : ℂ) :
    let c (k : Grid 4) := (torusOperatorFourierBasis 1).repr (bareGreen m hm (torusInitialDataL2 F)) k
    Summable (fun p : Grid 4 × Grid 4 ↦ ‖conj (c p.1) * c p.2‖ *
      ((1+Real.exp 2*(‖v‖+1+(torusCovarianceEndpointLipschitzConstant
        ![p.1,-p.1] ![p.2,-p.2] : ℝ)))/2)) := by
  intro c
  let e (p : Grid 4 × Grid 4) : RealTorusMode × RealTorusMode := ((p.1,false),(p.2,false))
  have he : Injective e := fun _ _ h ↦ Prod.ext
    (congrArg (fun p : RealTorusMode × RealTorusMode ↦ p.1.1) h)
    (congrArg (fun p : RealTorusMode × RealTorusMode ↦ p.2.1) h)
  have hS : Summable (fun p ↦ (unitTorusKernelWeight p^2)⁻¹^2) :=
    (ENNReal.summable_toReal unitTorusKernelWeight_inverse_sum.ne).congr
      (fun p ↦ ENNReal.toReal_ofReal (sq_nonneg _))
  obtain ⟨B,hB,hDecay⟩ := unitNativeFourierCoefficient_rapidBound F hF 5
  let D := m⁻¹*B
  have hD : 0 ≤ D := mul_nonneg (inv_nonneg.mpr hm.le) hB
  have hC (k : Grid 4) : unitTorusModeWeight (k,false)^5 * ‖c k‖ ≤ D := by
    have hGreen : c k = ((massiveFrequency m k : ℝ) : ℂ)⁻¹ * unitNativeFourierCoefficient F k := by
      simp only [c,bareGreen,torusFreeResolvent_repr,torusFreeResolventSymbol,massiveFrequency,
        Complex.ofReal_add,unitNativeFourierCoefficient_eq_repr]
    rw [hGreen,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (massiveFrequency_pos hm k).le,
      mul_left_comm]
    exact mul_le_mul (inv_anti₀ hm (massiveFrequency_ge m k)) (hDecay k)
      (mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_unitTorusModeWeight _)) _) (norm_nonneg _))
      (inv_nonneg.mpr hm.le)
  let A := (1+Real.exp 2*(‖v‖+1+16))/2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine Summable.of_norm_bounded _ ((hS.comp_injective he).mul_left (A*D^2)) fun p ↦ ?_
  let W := unitTorusKernelWeight (e p)
  have hW : 1 ≤ W := one_le_unitTorusKernelWeight _
  let E := (torusCovarianceEndpointLipschitzConstant ![p.1,-p.1] ![p.2,-p.2] : ℝ)
  have hE : E ≤ 16*W := torusCovarianceEndpointLipschitzConstant_conjugatePair_le_weight p.1 p.2
  have hFactor : (1+Real.exp 2*(‖v‖+1+E))/2 ≤ A*W := by
    dsimp only [A]
    have h₁ := mul_le_mul_of_nonneg_left hW (show 0 ≤ 1+Real.exp 2*(‖v‖+1) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hE (Real.exp_nonneg 2)
    nlinarith only [h₁,h₂]
  have hProd : W^5 * (‖c p.1‖*‖c p.2‖) ≤ D^2 := by
    calc
      _ = (unitTorusModeWeight (p.1,false)^5 * ‖c p.1‖) *
          (unitTorusModeWeight (p.2,false)^5 * ‖c p.2‖) := by
        simp only [W,e,unitTorusKernelWeight,mul_pow]
        ring
      _ ≤ _ := by
        rw [pow_two]
        exact mul_le_mul (hC p.1) (hC p.2)
          (mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_unitTorusModeWeight _)) _) (norm_nonneg _)) hD
  change ‖‖conj (c p.1) * c p.2‖ * ((1+Real.exp 2*(‖v‖+1+E))/2)‖ ≤ A*D^2*((W^2)⁻¹^2)
  rw [Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_conj]
  refine (mul_le_mul_of_nonneg_left hFactor (by positivity)).trans ?_
  rw [inv_pow,← pow_mul,← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos (zero_lt_one.trans_le hW) _)).2
  have h := mul_le_mul_of_nonneg_left hProd hA
  calc
    _ = A*(W^5*(‖c p.1‖*‖c p.2‖)) := by ring
    _ ≤ _ := h

end FixedMass
