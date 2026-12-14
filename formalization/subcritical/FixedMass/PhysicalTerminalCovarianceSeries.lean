import FixedMass.PhysicalTerminalCovarianceDensity
import FixedMass.PhysicalTerminalMovingCovarianceSum
import FixedMass.PhysicalTerminalMovingModeCumulants

/-! Absolute Fourier summability identifies the full terminal covariance
series with the polynomial in the continuous diagonal densities. -/

open Filter Function MeasureTheory PAM4D
open scoped BigOperators ComplexConjugate FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalCovarianceSeries_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalFourierDiagonalDensityTerm {J : Type*} (tests : J → PhysicalFourierComponent) (w : J → ℝ)
    (a : Fin 2) (j : J) : C(UnitTorus, ℝ) :=
  if (tests j).species = a then w j • ⟨physicalFourierComponentDiagonalFn (tests j),
    continuous_physicalFourierComponentDiagonalFn (tests j)⟩ else 0

def physicalFourierDiagonalDensitySeries {J : Type*} (tests : J → PhysicalFourierComponent) (w : J → ℝ)
    (a : Fin 2) : C(UnitTorus, ℝ) :=
  ∑' j, physicalFourierDiagonalDensityTerm tests w a j

private theorem abs_physicalFourierComponentDiagonalFn_le (u : PhysicalFourierComponent) (x : UnitTorus) :
    |physicalFourierComponentDiagonalFn u x| ≤ 1 := by
  let z := conj (torusOperatorModeFn 1 u.leftMode x)*torusOperatorModeFn 1 u.rightMode x
  have hz : ‖z‖ = 1 := by simp [z,norm_mul,Complex.norm_conj,norm_unitTorusOperatorModeFn]
  change |modeComponentValue u.isImag z| ≤ 1
  cases h : u.isImag
  · simpa only [modeComponentValue,h,Bool.false_eq_true,if_false,hz] using Complex.abs_re_le_norm z
  · simpa only [modeComponentValue,h,if_true,hz] using Complex.abs_im_le_norm z

theorem hasSum_physicalFourierDiagonalDensitySeries {J : Type*}
    (tests : J → PhysicalFourierComponent) (w : J → ℝ) (hw : Summable (fun j ↦ |w j|)) (a : Fin 2) :
    HasSum (physicalFourierDiagonalDensityTerm tests w a) (physicalFourierDiagonalDensitySeries tests w a) := by
  refine (Summable.of_norm_bounded _ hw fun j ↦ ?_).hasSum
  unfold physicalFourierDiagonalDensityTerm
  split
  · let U : C(UnitTorus, ℝ) := ⟨physicalFourierComponentDiagonalFn (tests j),
      continuous_physicalFourierComponentDiagonalFn (tests j)⟩
    change ‖w j • U‖ ≤ |w j|
    refine (norm_smul_le (w j) U).trans ?_
    rw [Real.norm_eq_abs]
    refine mul_le_of_le_one_right (abs_nonneg _) ((ContinuousMap.norm_le U zero_le_one).2 fun x ↦ ?_)
    exact abs_physicalFourierComponentDiagonalFn_le (tests j) x
  · simpa only [norm_zero] using abs_nonneg (w j)

private def unitTorusContinuousIntegral : C(UnitTorus, ℝ) →L[ℝ] ℝ :=
  (MeasureTheory.L1.integralCLM (α := UnitTorus) (E := ℝ) (μ := (volume : Measure UnitTorus))).comp
    (ContinuousMap.toLp (E := ℝ) 1 (volume : Measure UnitTorus) ℝ)

private theorem unitTorusContinuousIntegral_apply (U : C(UnitTorus, ℝ)) :
    unitTorusContinuousIntegral U = ∫ x, U x := by
  unfold unitTorusContinuousIntegral
  rw [ContinuousLinearMap.comp_apply,← MeasureTheory.L1.integral_eq,MeasureTheory.L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 1) (volume : Measure UnitTorus) U)

set_option maxHeartbeats 2100000 in
theorem physicalFourierCovarianceSeries_eq_densities {J : Type*}
    (ordinary : ℂ) (mixed : ℝ) (tests : J → PhysicalFourierComponent) (w : J → ℝ)
    (hw : Summable (fun j ↦ |w j|)) :
    let M (a : Fin 2 → J) (b : Fin 2 → Fin 2) := physicalTerminalModeCovarianceLimit ordinary mixed
      (tests (a 0)).species (tests (a 1)).species (fun i ↦ (physicalFourierSignArray tests a b i).1)
      (fun i ↦ (physicalFourierSignArray tests a b i).2)
    let D := physicalFourierDiagonalDensitySeries tests w
    (∑' z, physicalFourierCovarianceSummand tests w M z).re =
      ∫ x, ordinary.re * (D 0 x)^2 + 2*mixed*D 0 x*D 1 x + (D 1 x)^2 := by
  classical
  intro M D
  let C := ‖ordinary‖ + |mixed| + 1
  let Z := physicalFourierCovarianceSummand tests w M
  have hC : 0 ≤ C := by unfold C; positivity
  have hSum : Summable Z := by
    have hProd := hw.mul_of_nonneg hw (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
    have hOne : Summable (fun _ : Fin 2 → Fin 2 ↦ (1 : ℝ)) := (hasSum_fintype _).summable
    have hProd' := (hProd.mul_of_nonneg hOne (fun z ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (fun _ ↦ zero_le_one)).mul_left C
    refine Summable.of_norm_bounded _ hProd' fun z ↦ ?_
    let a : Fin 2 → J := ![z.1.1,z.1.2]
    have hM : ‖M a z.2‖ ≤ C := by
      have h' : ∀ i j : Fin 2, ‖physicalTerminalCovarianceMass ordinary mixed i j‖ ≤ C := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [physicalTerminalCovarianceMass,C,Complex.norm_real,Real.norm_eq_abs] <;>
          linarith only [norm_nonneg ordinary,abs_nonneg mixed]
      let Z := if (physicalFourierSignArray tests a z.2 0).2 + (physicalFourierSignArray tests a z.2 1).2 =
        (physicalFourierSignArray tests a z.2 0).1 + (physicalFourierSignArray tests a z.2 1).1 then (1 : ℂ) else 0
      have hZ : ‖Z‖ ≤ 1 := by unfold Z; split <;> simp
      change ‖physicalTerminalCovarianceMass ordinary mixed (tests (a 0)).species (tests (a 1)).species * Z‖ ≤ C
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hZ).trans (h' _ _)
    have hW : ‖physicalFourierSignWeight tests w a z.2‖ ≤ |w (a 0)| * |w (a 1)| := by
      simp only [physicalFourierSignWeight,norm_mul,norm_prod,Fin.prod_univ_two,Complex.norm_real,Real.norm_eq_abs]
      have h := mul_le_mul (norm_modeComponentCoeff_le_one (tests (a 0)).isImag (z.2 0))
        (norm_modeComponentCoeff_le_one (tests (a 1)).isImag (z.2 1)) (norm_nonneg _) zero_le_one
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (h.trans_eq (one_mul _))
    change ‖physicalFourierSignWeight tests w a z.2 * M a z.2‖ ≤ C*((|w (a 0)| * |w (a 1)|)*1)
    rw [norm_mul,mul_one,mul_comm C]
    exact mul_le_mul hW hM (norm_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  let S (s : Finset J) := ((s.product s).product (Finset.univ : Finset (Fin 2 → Fin 2)))
  have hS : Tendsto S atTop atTop := by
    refine tendsto_atTop.2 fun u ↦ ?_
    let v := (u.image fun p ↦ p.1.1) ∪ (u.image fun p ↦ p.1.2)
    filter_upwards [eventually_ge_atTop v] with s hs
    intro p hp
    have h₁ := hs (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun p ↦ p.1.1) hp))
    have h₂ := hs (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun p ↦ p.1.2) hp))
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h₁,h₂⟩,Finset.mem_univ _⟩
  have hLeft : Tendsto (fun s : Finset J ↦ (∑ z ∈ S s, Z z).re) atTop (𝓝 (∑' z, Z z).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (hSum.hasSum.comp hS)
  let d (a : Fin 2) (s : Finset J) := ∑ j ∈ s, physicalFourierDiagonalDensityTerm tests w a j
  have hD (a : Fin 2) : Tendsto (d a) atTop (𝓝 (D a)) := hasSum_physicalFourierDiagonalDensitySeries tests w hw a
  let Q (u v : C(UnitTorus, ℝ)) := ContinuousMap.const UnitTorus ordinary.re * u^2 +
    ContinuousMap.const UnitTorus (2*mixed) * u*v + v^2
  have hQ : Tendsto (fun s ↦ Q (d 0 s) (d 1 s)) atTop (𝓝 (Q (D 0) (D 1))) := by
    unfold Q
    exact (((hD 0).pow 2).const_mul _).add (((hD 0).const_mul _).mul (hD 1)) |>.add ((hD 1).pow 2)
  have hR := unitTorusContinuousIntegral.continuous.continuousAt.tendsto.comp hQ
  have hRight : Tendsto (fun s : Finset J ↦ (∑ z ∈ S s, Z z).re) atTop
      (𝓝 (∫ x, ordinary.re * (D 0 x)^2 + 2*mixed*D 0 x*D 1 x + (D 1 x)^2)) := by
    have hLim : unitTorusContinuousIntegral (Q (D 0) (D 1)) =
        ∫ x, ordinary.re * (D 0 x)^2 + 2*mixed*D 0 x*D 1 x + (D 1 x)^2 := by
      rw [unitTorusContinuousIntegral_apply]
      rfl
    rw [← hLim]
    refine hR.congr fun s ↦ ?_
    have hEq : physicalTerminalFiniteModeVariance ordinary mixed (tests ∘ (Subtype.val : ↥s → J)) (w ∘ Subtype.val) =
        (∑ z ∈ S s, Z z).re :=
      congrArg Complex.re (physicalFourierCovarianceSum_eq_finset s tests w M)
    change unitTorusContinuousIntegral (Q (d 0 s) (d 1 s)) = (∑ z ∈ S s,Z z).re
    rw [← hEq,physicalTerminalFiniteModeVariance_eq_densities,unitTorusContinuousIntegral_apply]
    congr 1
    funext x
    have hD (a : Fin 2) :
        d a s x = physicalFourierDiagonalDensity (tests ∘ (Subtype.val : ↥s → J)) (w ∘ Subtype.val) a x := by
      unfold d physicalFourierDiagonalDensity
      rw [ContinuousMap.sum_apply]
      let E (j : J) := if (tests j).species = a then w j*physicalFourierComponentDiagonalFn (tests j) x else 0
      change (∑ j ∈ s, physicalFourierDiagonalDensityTerm tests w a j x) = ∑ j : ↥s, E j.1
      calc
        _ = ∑ j ∈ s, E j := Finset.sum_congr rfl fun j _ ↦ by
          unfold E physicalFourierDiagonalDensityTerm
          split <;> rfl
        _ = _ := (Finset.sum_finset_coe E s).symm
    simp only [Function.comp_apply,Q,ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply,
      ContinuousMap.const_apply,hD]
  exact tendsto_nhds_unique hLeft hRight

end
end FixedMass
