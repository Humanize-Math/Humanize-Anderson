import FixedMass.PhysicalMixedModeCumulantBound

/-! Real and imaginary components of the literal complex Fourier modes. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance physicalMixedModeComponents_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω}
  [IsProbabilityMeasure P] {n : ℕ}

theorem torusOperatorKernelCoeff_neg_eq_conj (V : UnitTorusOperator)
    (hV : ∀ f, unitTorusL2Conjugation (V f) = V (unitTorusL2Conjugation f))
    (k l : Grid 4) :
    torusOperatorKernelCoeff V (-k) (-l) = conj (torusOperatorKernelCoeff V k l) := by
  have h := inner_unitTorusL2Conjugation (torusOperatorMode 1 k) (V (torusOperatorMode 1 l))
  rw [hV,unitTorusL2Conjugation_mode,unitTorusL2Conjugation_mode] at h
  exact h

omit [Fintype I] [IsProbabilityMeasure P] in
theorem physicalMixedVZOperators_conjugation_commutes
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m δ r B : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hr : 0 < r) (hB : 0 ≤ B)
    (strength ε counterterm : ℝ) (q : Fin n → ScreeningRadius)
    (p : Ω × (Fin n → UnitTorusCandidate)) (i : Fin 2) (f : UnitTorusL2) :
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
    physicalScreeningGapAt m hm hr δ (U.operator p) →
    let V := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hB strength ε counterterm q
    unitTorusL2Conjugation (V i p f) = V i p (unitTorusL2Conjugation f) := by
  intro U hGap V
  fin_cases i
  · have hInv := screenedFactor_isUnit_of_positive_gap hm (pow_pos hr 2)
      (div_pos hδ (pow_pos hr 2)) (U.operator p) (U.operator_inner_symmetric p) hGap
    exact effectivePotential_conjugation_commutes hm (pow_pos hr 2) hInv (U.operator_conjugation_commutes p) f
  · apply unitTorusL2Conjugation_torusMultiplication
    intro x
    have h : conj (φ.sample W ε p.1 x) = φ.sample W ε p.1 x := by
      apply Complex.ext
      · simp
      · simp [φ.sample_real]
    simp only [ContinuousMap.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, h]

def modeComponentValue (isImag : Bool) (z : ℂ) : ℝ := if isImag then z.im else z.re

def modeComponentCoeff (isImag : Bool) (s : Fin 2) : ℂ :=
  if isImag then ![-Complex.I/2, Complex.I/2] s else 1/2

def modeComponentSign (x : Grid 4) (s : Fin 2) : Grid 4 := if s = 0 then x else -x

theorem ofReal_modeComponentValue_eq (isImag : Bool) (z : ℂ) :
    (modeComponentValue isImag z : ℂ) = modeComponentCoeff isImag 0 * z +
      modeComponentCoeff isImag 1 * conj z := by
  cases isImag <;> apply Complex.ext <;>
    norm_num [modeComponentValue,modeComponentCoeff,Complex.mul_re,Complex.mul_im,Complex.div_re,
      Complex.div_im, Complex.normSq_apply] <;> ring

open scoped Classical in
set_option maxHeartbeats 1300000 in
theorem uvOrderedCumulant_physicalModeComponents_eq {t g : ℝ} (ht : 0 < t)
    (V : I → Ω → UnitTorusOperator) (k l : I → Grid 4) (isImag : I → Bool)
    (hV : ∀ᵐ ω ∂P, ∀ i f, unitTorusL2Conjugation (V i ω f) = V i ω (unitTorusL2Conjugation f))
    (hLp : ∀ i, MemLp (fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V i z.2) z.1)
      (Fintype.card I) (((volume : Measure UnitTorus).prod volume).prod P)) :
    uvOrderedCumulant P
      (fun i ω ↦ (modeComponentValue (isImag i) ((g : ℂ)⁻¹ * torusOperatorKernelCoeff (V i ω) (k i) (l i)) : ℂ)) =
    ∑ a : I → Fin 2, (∏ i, modeComponentCoeff (isImag i) (a i)) *
      uvOrderedCumulant P (fun i ω ↦ (g : ℂ)⁻¹ *
        torusOperatorKernelCoeff (V i ω) (modeComponentSign (k i) (a i)) (modeComponentSign (l i) (a i))) := by
  let Z (i : I) (s : Fin 2) (ω : Ω) := (g : ℂ)⁻¹ *
    torusOperatorKernelCoeff (V i ω) (modeComponentSign (k i) s) (modeComponentSign (l i) s)
  let X (i : I) (s : Fin 2) (ω : Ω) := modeComponentCoeff (isImag i) s * Z i s ω
  have hEq : ∀ᵐ ω ∂P, ∀ i : I,
      (modeComponentValue (isImag i) ((g : ℂ)⁻¹ * torusOperatorKernelCoeff (V i ω) (k i) (l i)) : ℂ) =
        ∑ s : Fin 2, X i s ω := hV.mono fun ω hω i ↦ by
    rw [ofReal_modeComponentValue_eq, Fin.sum_univ_two]
    have h := torusOperatorKernelCoeff_neg_eq_conj (V i ω) (hω i) (k i) (l i)
    have hOne : (1 : Fin 2) ≠ 0 := by decide
    simp only [X,Z,modeComponentSign,↓reduceIte,hOne,map_mul,map_inv₀,Complex.conj_ofReal,h]
  have hCongr : uvOrderedCumulant P
      (fun i ω ↦ (modeComponentValue (isImag i) ((g : ℂ)⁻¹ * torusOperatorKernelCoeff (V i ω) (k i) (l i)) : ℂ)) =
      uvOrderedCumulant P (fun i ω ↦ ∑ s : Fin 2, X i s ω) := by
    unfold uvOrderedCumulant
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    exact integral_congr_ae (hEq.mono fun _ h ↦ Finset.prod_congr rfl fun i _ ↦ h i.1)
  have hBlock (a : I → Fin 2) (p : Setoid I) (b : Quotient p) :
      Integrable (fun ω ↦ ∏ i : UVDependentBlock p b, X i.1 (a i.1) ω) P := by
    let k' (i : I) := modeComponentSign (k i) (a i)
    let l' (i : I) := modeComponentSign (l i) (a i)
    let c (i : UVDependentBlock p b) := modeComponentCoeff (isImag i.1) (a i.1) * (g : ℂ)⁻¹
    have h := (physicalHeatMode_coeffBlock_integrable_of_memLp ht V k' l' hLp p b).const_mul (∏ i, c i)
    refine h.congr (ae_of_all _ fun ω ↦ ?_)
    change (∏ i, c i) * (∏ i : UVDependentBlock p b, torusOperatorKernelCoeff (V i.1 ω) (k' i.1) (l' i.1)) =
      ∏ i : UVDependentBlock p b, X i.1 (a i.1) ω
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ mul_assoc _ _ _
  rw [hCongr, uvOrderedCumulant_sum_choices X hBlock]
  apply Finset.sum_congr rfl
  intro a _
  simp only [X,uvOrderedCumulant_mul_slots,Z]

open scoped Classical in
set_option maxHeartbeats 1300000 in
theorem integrable_physicalModeComponents_block {t g : ℝ} (ht : 0 < t)
    (V : I → Ω → UnitTorusOperator) (k l : I → Grid 4) (isImag : I → Bool)
    (hV : ∀ᵐ ω ∂P, ∀ i f, unitTorusL2Conjugation (V i ω f) = V i ω (unitTorusL2Conjugation f))
    (hLp : ∀ i, MemLp (fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V i z.2) z.1)
      (Fintype.card I) (((volume : Measure UnitTorus).prod volume).prod P))
    (p : Setoid I) (b : Quotient p) (w : I → ℝ) :
    Integrable (fun ω ↦ ∏ i : UVDependentBlock p b, (w i.1 : ℂ) *
      (modeComponentValue (isImag i.1) ((g : ℂ)⁻¹ * torusOperatorKernelCoeff (V i.1 ω) (k i.1) (l i.1)) : ℂ)) P := by
  let J := UVDependentBlock p b
  let Y (i : I) (s : Fin 2) (ω : Ω) := torusOperatorKernelCoeff (V i ω) (modeComponentSign (k i) s)
    (modeComponentSign (l i) s)
  let C (i : I) (s : Fin 2) := (w i : ℂ) * modeComponentCoeff (isImag i) s * (g : ℂ)⁻¹
  let X (i : J) (s : Fin 2) (ω : Ω) := C i.1 s * Y i.1 s ω
  have hEq : ∀ᵐ ω ∂P, ∀ i : J,
      (w i.1 : ℂ) * (modeComponentValue (isImag i.1) ((g : ℂ)⁻¹ *
        torusOperatorKernelCoeff (V i.1 ω) (k i.1) (l i.1)) : ℂ) = ∑ s : Fin 2, X i s ω :=
    hV.mono fun ω hω i ↦ by
      rw [ofReal_modeComponentValue_eq, Fin.sum_univ_two]
      have h := torusOperatorKernelCoeff_neg_eq_conj (V i.1 ω) (hω i.1) (k i.1) (l i.1)
      have hOne : (1 : Fin 2) ≠ 0 := by decide
      simp only [X,C,Y,modeComponentSign,↓reduceIte,hOne,map_mul,map_inv₀,Complex.conj_ofReal,h]
      ring
  have hI (a : J → Fin 2) : Integrable (fun ω ↦ ∏ i : J, X i (a i) ω) P := by
    let a' (i : I) : Fin 2 := if hi : Quotient.mk p i = b then a ⟨i,hi⟩ else 0
    let k' (i : I) := modeComponentSign (k i) (a' i)
    let l' (i : I) := modeComponentSign (l i) (a' i)
    have h := (physicalHeatMode_coeffBlock_integrable_of_memLp ht V k' l' hLp p b).const_mul
      (∏ i : J, C i.1 (a i))
    refine h.congr (ae_of_all _ fun ω ↦ ?_)
    change (∏ i : J, C i.1 (a i)) *
        (∏ i : J, torusOperatorKernelCoeff (V i.1 ω) (k' i.1) (l' i.1)) = ∏ i : J, X i (a i) ω
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hAt : a' i.1 = a i := dif_pos i.2
    simp only [k',l',X,Y,hAt]
  have hSum := integrable_finset_sum (Finset.univ : Finset (J → Fin 2)) fun a _ ↦ hI a
  refine hSum.congr (hEq.mono fun ω hω ↦ ?_)
  change (∑ a : J → Fin 2, ∏ i : J, X i (a i) ω) = _
  exact (Fintype.prod_sum (κ := fun _ : J ↦ Fin 2) (fun i s ↦ X i s ω)).symm.trans
    (Finset.prod_congr rfl fun i _ ↦ (hω i).symm)

end FixedMass
