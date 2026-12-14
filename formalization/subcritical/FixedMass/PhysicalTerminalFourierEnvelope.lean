import FixedMass.PhysicalTerminalOrdinaryCovariance
import FixedMass.PhysicalMixedModeComponents

/-! Polynomial fixed-frequency variance control inside the active
terminal cutoff. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal FixedMass InnerProductSpace NNReal Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalFourierEnvelope_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem squareSum_unit_periodicFrequency_neg (k : Grid 4) :
    squareSum (periodicFrequency 1 (-k)) = squareSum (periodicFrequency 1 k) := by
  simp only [squareSum,periodicFrequency,gridPoint,Pi.neg_apply,Int.cast_neg,mul_neg,neg_sq]

private theorem norm_two_heatSymbols_conjugate_pair {t a : ℝ} (k l : Grid 4)
    (ha : t * (squareSum (periodicFrequency 1 k) + squareSum (periodicFrequency 1 l)) ≤ a) :
    Real.exp (-2*a) ≤ ‖∏ i : Fin 2, conj (torusHeatSymbol 1 t (![k,-k] i)) *
        torusHeatSymbol 1 t (![l,-l] i)‖ := by
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,norm_mul,Complex.norm_conj,
    torusHeatSymbol,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re,squareSum_unit_periodicFrequency_neg]
  simp_rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith only [ha])

set_option maxHeartbeats 1300000 in
theorem norm_normalized_conjugate_modeCovariance_le {t g a : ℝ} (ht : 0 < t)
    (V : Ω → UnitTorusOperator) (k l : Grid 4) (e : Fin 2 × Bool ≃ Fin 4)
    (ha : t * (squareSum (periodicFrequency 1 k) + squareSum (periodicFrequency 1 l)) ≤ a)
    (hLp : MemLp (fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V z.2) z.1)
      2 (((volume : Measure UnitTorus).prod volume).prod P))
    (hC : Measurable (physicalHeatCumulant P ht (fun _ : Fin 2 ↦ V)))
    (hI : Integrable (physicalHeatCumulant P ht (fun _ : Fin 2 ↦ V)))
    (hS : ∀ a z, physicalHeatCumulant P ht (fun _ : Fin 2 ↦ V) ((a + ·) ∘ z) =
      physicalHeatCumulant P ht (fun _ : Fin 2 ↦ V) z)
    (hM : Integrable (fun z : Fin 3 → UnitTorus ↦ ‖physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) e z‖ *
      ∑ i, ‖z i‖)) :
    let F := physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) e
    ‖uvOrderedCumulant P (fun i p ↦ (g : ℂ)⁻¹ * torusOperatorKernelCoeff (V p) (![k,-k] i) (![l,-l] i))‖ ≤
      Real.exp (2*a) * ((g^2)⁻¹ *
        (‖∫ z, F z‖ + (torusCovarianceEndpointLipschitzConstant ![k,-k] ![l,-l] : ℝ) *
          ∫ z : Fin 3 → UnitTorus, ‖F z‖ * ∑ i, ‖z i‖)) := by
  intro F
  let k' : Fin 2 → Grid 4 := ![k,-k]
  let l' : Fin 2 → Grid 4 := ![l,-l]
  let s := ∏ i : Fin 2, conj (torusHeatSymbol 1 t (k' i)) * torusHeatSymbol 1 t (l' i)
  let B := (torusCovarianceEndpointLipschitzConstant k' l' : ℝ≥0)
  let C := uvOrderedCumulant P (fun i p ↦ torusOperatorKernelCoeff (V p) (k' i) (l' i))
  let D := ∫ z, F z
  let R := ∫ z : Fin 3 → UnitTorus, ‖F z‖ * ∑ i, ‖z i‖
  have h := norm_physicalModeCovariance_sub_diagonal_le k' l' e ht (fun _ ↦ V)
    (fun _ ↦ hLp) hC hI hS hM
  have hDiag : (∫ x, ∏ i : Fin 2 × Bool, torusCovarianceEndpointTest k' l' i x) = 1 := by
    rw [integral_torusCovarianceEndpointTest_diag]
    simp [k',l']
  rw [hDiag,mul_one] at h
  have hB : ‖s*C‖ ≤ ‖D‖+(B : ℝ)*R := by
    change ‖s*C-D‖ ≤ (B : ℝ)*R at h
    calc
      _ = ‖(s*C-D)+D‖ := by rw [sub_add_cancel]
      _ ≤ ‖s*C-D‖+‖D‖ := norm_add_le _ _
      _ ≤ _ := (add_le_add_right h _).trans_eq (add_comm _ _)
  have hLow : Real.exp (-2*a) ≤ ‖s‖ := norm_two_heatSymbols_conjugate_pair k l ha
  have hCN : ‖C‖ ≤ Real.exp (2*a)*(‖D‖+(B : ℝ)*R) := by
    have hb := (mul_le_mul_of_nonneg_right hLow (norm_nonneg C)).trans (by simpa only [norm_mul] using hB)
    have hh := mul_le_mul_of_nonneg_left hb (Real.exp_nonneg (2*a))
    rw [← mul_assoc,← Real.exp_add,show 2*a + (-2*a) = 0 by ring,Real.exp_zero,one_mul] at hh
    exact hh
  have hNorm : ‖uvOrderedCumulant P (fun i p ↦ (g : ℂ)⁻¹ * torusOperatorKernelCoeff (V p) (k' i) (l' i))‖ =
      (g^2)⁻¹ * ‖C‖ := by
    rw [uvOrderedCumulant_mul_slots,Finset.prod_const, Finset.card_univ,Fintype.card_fin,norm_mul,norm_pow,
      norm_inv,Complex.norm_real,Real.norm_eq_abs,inv_pow,sq_abs]
  rw [hNorm]
  exact (mul_le_mul_of_nonneg_left hCN (inv_nonneg.mpr (sq_nonneg _))).trans_eq (by ring)

theorem integral_sq_norm_sub_mean_eq_conjugateCumulant
    (X : Ω → ℂ) (hX : MemLp X 2 P) :
    (∫ p, ‖X p - ∫ ω, X ω ∂P‖^2 ∂P) =
      (uvOrderedCumulant P ![X, fun p ↦ conj (X p)]).re := by
  let m := ∫ p, X p ∂P
  let A (p : Ω) := X p - m
  let Xc (p : Ω) := conj (X p)
  let Z (p : Ω) := X p * Xc p
  have hXi := hX.integrable (by norm_num)
  have hXc : MemLp Xc 2 P := hX.mono (Complex.continuous_conj.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (ae_of_all _ fun p ↦ by simp [Xc,Complex.norm_conj])
  have hZi : Integrable Z P := hX.integrable_mul hXc
  have hXci := hXc.integrable (by norm_num)
  have hAA (p : Ω) : ((‖A p‖^2 : ℝ) : ℂ) = (X p - m) * (Xc p - conj m) := by
    rw [Complex.sq_norm,← Complex.mul_conj]
    simp only [A,Xc,map_sub]
  have hEq : (fun p ↦ ((‖A p‖^2 : ℝ) : ℂ)) =
      fun p ↦ Z p - conj m * X p - m * Xc p + m * conj m := by
    funext p
    rw [hAA]
    dsimp only [Z]
    ring
  have hC1 := hXi.const_mul (conj m)
  have hC2 := hXci.const_mul m
  have hConj : (∫ p, Xc p ∂P) = conj m := integral_conj
  have hMean : (∫ p, ((‖A p‖^2 : ℝ) : ℂ) ∂P) = (∫ p, Z p ∂P) - m * conj m := by
    have hAdd := integral_add ((hZi.sub hC1).sub hC2) (integrable_const (m * conj m))
    have hSub₂ := integral_sub (hZi.sub hC1) hC2
    have hSub₁ := integral_sub hZi hC1
    simp only [Pi.sub_apply] at hAdd hSub₂ hSub₁
    rw [hEq,hAdd,hSub₂,hSub₁]
    simp only [hConj,integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
    change (∫ p, Z p ∂P) - conj m*m - m*conj m + m*conj m = _
    ring
  have h := congrArg Complex.re hMean
  rw [integral_complex_ofReal,Complex.ofReal_re] at h
  simpa only [A,m,Z,Xc,uvOrderedCumulant_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
    hConj] using h

theorem integral_abs_re_sub_mean_le_conjugateCumulant
    (X : Ω → ℂ) (hX : MemLp X 2 P) :
    (∫ p, |(X p).re - (∫ ω, X ω ∂P).re| ∂P) ≤
      (1 + ‖uvOrderedCumulant P ![X, fun p ↦ conj (X p)]‖)/2 := by
  let m := ∫ p, X p ∂P
  let F (p : Ω) := |(X p).re-m.re|
  let G (p : Ω) := ‖X p-m‖^2
  have hM : MemLp (fun p ↦ X p-m) 2 P := hX.sub (memLp_const m)
  have hI : Integrable G P := (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).1 hM
  have hF (p : Ω) : F p ≤ (1+G p)/2 := by
    have hAbs : F p ≤ ‖X p-m‖ := by
      simpa only [F,Complex.sub_re] using Complex.abs_re_le_norm (X p-m)
    dsimp only [G]
    nlinarith only [hAbs, sq_nonneg (‖X p-m‖-1)]
  have hB : Integrable (fun p ↦ (1+G p)/2) P := ((integrable_const _).add hI).div_const _
  have hFM : AEStronglyMeasurable F P := by
    simpa only [F,Complex.sub_re] using (continuous_abs.comp Complex.continuous_re).comp_aestronglyMeasurable
      hM.aestronglyMeasurable
  have hFi : Integrable F P := hB.mono' hFM
    (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs,abs_abs]; exact hF p)
  refine (integral_mono hFi hB hF).trans ?_
  rw [integral_div,integral_add (integrable_const _) hI,integral_const,measureReal_univ_eq_one,one_smul,
    integral_sq_norm_sub_mean_eq_conjugateCumulant X hX]
  exact div_le_div_of_nonneg_right (add_le_add_left (Complex.re_le_norm _) _) (by norm_num)

theorem integral_norm_sub_mean_le_conjugateCumulant
    (X : Ω → ℂ) (hX : MemLp X 2 P) :
    (∫ p, ‖X p - ∫ ω, X ω ∂P‖ ∂P) ≤
      (1 + ‖uvOrderedCumulant P ![X, fun p ↦ conj (X p)]‖)/2 := by
  let m := ∫ p, X p ∂P
  let F (p : Ω) := ‖X p-m‖
  let G (p : Ω) := F p^2
  have hM : MemLp (fun p ↦ X p-m) 2 P := hX.sub (memLp_const m)
  have hI : Integrable G P := (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).1 hM
  have hF (p : Ω) : F p ≤ (1+G p)/2 := by
    dsimp only [G]
    nlinarith only [sq_nonneg (F p-1)]
  have hB : Integrable (fun p ↦ (1+G p)/2) P := ((integrable_const _).add hI).div_const _
  change (∫ p, F p ∂P) ≤ _
  refine (integral_mono (hM.integrable (by norm_num)).norm hB hF).trans ?_
  rw [integral_div,integral_add (integrable_const _) hI,integral_const,measureReal_univ_eq_one,one_smul]
  change (1 + ∫ p, ‖X p - ∫ ω, X ω ∂P‖^2 ∂P)/2 ≤ _
  rw [integral_sq_norm_sub_mean_eq_conjugateCumulant X hX]
  exact div_le_div_of_nonneg_right (add_le_add_left (Complex.re_le_norm _) _) (by norm_num)

open scoped Classical in
set_option maxHeartbeats 1300000 in
theorem memLp_normalized_torusOperatorKernelCoeff_of_heat
    {t g : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator) (k l : Grid 4)
    (hV : ∀ f, Measurable (fun p ↦ V p f))
    (hReal : ∀ᵐ p ∂P, ∀ f, unitTorusL2Conjugation (V p f) = V p (unitTorusL2Conjugation f))
    (hLp : MemLp (fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V z.2) z.1)
      2 (((volume : Measure UnitTorus).prod volume).prod P)) :
    MemLp (fun p ↦ (g : ℂ)⁻¹ * torusOperatorKernelCoeff (V p) k l) 2 P := by
  let e (i : Grid 4) := torusOperatorMode 1 i
  let K (p : Ω) := torusOperatorKernelCoeff (V p) k l
  have hK : Measurable K := measurable_kernelPair hV (e k) (e l)
  let s : Setoid (Fin 2) := ⊤
  let b : Quotient s := Quotient.mk s 0
  let E : UVDependentBlock s b ≃ Fin 2 := Equiv.subtypeUnivEquiv fun i ↦ by
    apply Quotient.sound
    trivial
  let Z (i : Fin 2) (p : Ω) := torusOperatorKernelCoeff (V p) (![k,-k] i) (![l,-l] i)
  have hProd := physicalHeatMode_coeffBlock_integrable_of_memLp ht (fun _ : Fin 2 ↦ V)
    ![k,-k] ![l,-l] (fun i ↦ by simpa only [Fintype.card_fin,Nat.cast_ofNat] using hLp) s b
  have hZ : Integrable (fun p ↦ K p * conj (K p)) P := by
    refine hProd.congr (hReal.mono fun p hp ↦ ?_)
    calc
      _ = ∏ i : Fin 2, Z i p := E.prod_comp (fun i ↦ Z i p)
      _ = _ := by
        rw [Fin.prod_univ_two]
        simp only [Z,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
          torusOperatorKernelCoeff_neg_eq_conj (V p) hp,K]
  have hK' : MemLp K 2 P := (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).2 (hZ.re.congr
    (ae_of_all _ fun p ↦ by
      change (K p * conj (K p)).re = ‖K p‖^2
      rw [Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]))
  exact hK'.const_smul (g : ℂ)⁻¹

set_option maxHeartbeats 1300000 in
theorem integral_norm_centered_normalized_fourierMode_le {t g a : ℝ} (ht : 0 < t)
    (V : Ω → UnitTorusOperator) (k l : Grid 4) (e : Fin 2 × Bool ≃ Fin 4)
    (ha : t * (squareSum (periodicFrequency 1 k) + squareSum (periodicFrequency 1 l)) ≤ a)
    (hV : ∀ f, Measurable (fun p ↦ V p f))
    (hReal : ∀ᵐ p ∂P, ∀ f, unitTorusL2Conjugation (V p f) = V p (unitTorusL2Conjugation f))
    (hLp : MemLp (fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V z.2) z.1)
      2 (((volume : Measure UnitTorus).prod volume).prod P))
    (hC : Measurable (physicalHeatCumulant P ht (fun _ : Fin 2 ↦ V)))
    (hI : Integrable (physicalHeatCumulant P ht (fun _ : Fin 2 ↦ V)))
    (hS : ∀ a z, physicalHeatCumulant P ht (fun _ : Fin 2 ↦ V) ((a + ·) ∘ z) =
      physicalHeatCumulant P ht (fun _ : Fin 2 ↦ V) z)
    (hM : Integrable (fun z : Fin 3 → UnitTorus ↦ ‖physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) e z‖ *
      ∑ i, ‖z i‖)) :
    let F := physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) e
    let X (p : Ω) := (g : ℂ)⁻¹ * torusOperatorKernelCoeff (V p) k l
    (∫ p, ‖X p - (∫ ω, X ω ∂P)‖ ∂P) ≤
      (1 + Real.exp (2*a) * ((g^2)⁻¹ *
        (‖∫ z, F z‖ + (torusCovarianceEndpointLipschitzConstant ![k,-k] ![l,-l] : ℝ) *
          ∫ z : Fin 3 → UnitTorus, ‖F z‖ * ∑ i, ‖z i‖)))/2 := by
  intro F X
  let Z (p : Ω) := (g : ℂ)⁻¹ * torusOperatorKernelCoeff (V p) (-k) (-l)
  have hX : MemLp X 2 P := memLp_normalized_torusOperatorKernelCoeff_of_heat ht V k l hV hReal hLp
  have h := integral_norm_sub_mean_le_conjugateCumulant X hX
  have hXZ : (fun p ↦ conj (X p)) =ᵐ[P] Z := hReal.mono fun p hp ↦ by
    simp only [X,Z,map_mul,map_inv₀,Complex.conj_ofReal,torusOperatorKernelCoeff_neg_eq_conj (V p) hp]
  have hCums : uvOrderedCumulant P ![X, fun p ↦ conj (X p)] =
      uvOrderedCumulant P (fun i p ↦ (g : ℂ)⁻¹ * torusOperatorKernelCoeff (V p) (![k,-k] i) (![l,-l] i)) := by
    rw [uvOrderedCumulant_two,uvOrderedCumulant_two]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
    rw [integral_congr_ae (hXZ.mono fun p hp ↦ congrArg (fun z ↦ X p*z) hp),
      integral_congr_ae hXZ]
  rw [hCums] at h
  exact h.trans (div_le_div_of_nonneg_right (add_le_add_left
    (norm_normalized_conjugate_modeCovariance_le (g := g) ht V k l e ha hLp hC hI hS hM) _)
    (by norm_num))

end FixedMass
