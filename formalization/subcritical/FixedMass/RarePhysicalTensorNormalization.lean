import FixedMass.RarePhysicalOuterResidualBound
import FixedMass.RareWeightedProbeNorm
import FixedMass.RarePhysicalLinearTensor

/-! Exact normalization of compact tensor tests keeps the exceptional
event constant independent of their support and weighted sizes. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

theorem physicalResidualTensorTest_single_smul (a s t v : ℝ) (f k : C(UnitTorus, ℝ)) :
    physicalResidualTensorTest (fun _ : Unit ↦ a) (fun _ ↦ f) (fun _ ↦ k)
      (fun _ ↦ s) (fun _ ↦ t) v =
    a • physicalResidualTensorTest (fun _ : Unit ↦ 1) (fun _ ↦ f) (fun _ ↦ k)
      (fun _ ↦ s) (fun _ ↦ t) v := by
  ext p
  simp only [physicalResidualTensorTest,physicalCoarseTensorTest,Fintype.sum_unique,one_mul,
    ContinuousMap.coe_mk,ContinuousMap.smul_apply,smul_eq_mul]
  ring

theorem physicalMixedHeatTensorFunctional_single_smul (a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (f k : C(UnitTorus, ℝ)) (V : UnitTorusOperator) :
    physicalMixedHeatTensorFunctional (fun _ : Unit ↦ a) (fun _ ↦ f) (fun _ ↦ k)
      (fun _ ↦ s) (fun _ ↦ t) (fun _ ↦ hs) (fun _ ↦ ht) V =
    a*physicalMixedHeatTensorFunctional (fun _ : Unit ↦ 1) (fun _ ↦ f) (fun _ ↦ k)
      (fun _ ↦ s) (fun _ ↦ t) (fun _ ↦ hs) (fun _ ↦ ht) V := by
  simp only [physicalMixedHeatTensorFunctional_apply,Fintype.sum_unique,one_mul]

theorem exists_rarePhysicalOuterResidual_unit_bound {D : ℝ} (hD : 0 ≤ D) :
    ∃ B ≥ 1, ∀ (L : ℝ) [Fact (0 < L)] {f k : C(Coordinates 4, ℝ)}
      (hfc : HasCompactSupport (f : Coordinates 4 → ℝ)) (hkc : HasCompactSupport (k : Coordinates 4 → ℝ))
      (hFs : tsupport (f : Coordinates 4 → ℝ) ⊆ rareCenteredOpenCell L)
      (hKs : tsupport (k : Coordinates 4 → ℝ) ⊆ rareCenteredOpenCell L),
      let a := rareWeightedProbeNorm f
      let b := rareWeightedProbeNorm k
      ∀ {s t v : ℝ}, 0 < a*b →
      s-v ∈ Icc 0 (D*(L⁻¹)^2) → t-v ∈ Icc 0 (D*(L⁻¹)^2) →
      ∀ x y : UnitTorus,
      ‖physicalResidualTensorTest (fun _ : Unit ↦ (a*b)⁻¹)
        (fun _ ↦ rarePhysicalOuterTest L f.continuous hfc hFs)
        (fun _ ↦ rarePhysicalOuterTest L k.continuous hkc hKs)
        (fun _ ↦ s) (fun _ ↦ t) v (x,y)‖ ≤ (B/(L⁻¹)^2)*coarsePolynomialWeight L⁻¹ x := by
  obtain ⟨B,hB,hTest⟩ := exists_rarePhysicalOuterResidual_bound hD
  refine ⟨B,hB,?_⟩
  intro L _ f k hfc hkc hFs hKs a b s t v hPos hs ht x y
  have ha := rareWeightedProbeNorm_nonneg f hfc
  have hb := rareWeightedProbeNorm_nonneg k hkc
  have h := hTest L f.continuous k.continuous hfc hkc hFs hKs ha hb
    (le_rareWeightedProbeNorm f hfc) (le_rareWeightedProbeNorm k hkc) hs ht x y
  rw [physicalResidualTensorTest_single_smul,ContinuousMap.smul_apply,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hPos.le)]
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hPos.le)).trans_eq ?_
  have hL : 0 < L := Fact.out
  field_simp [hPos.ne',(inv_pos.mpr hL).ne']
  <;> ring

theorem exists_rareWeighted_unnormalized_error_tail
    {I : Type*} {l : Filter I} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) (L η : I → ℝ) (X Y : ∀ i, Ω i → ℝ)
    {A : ℝ} (hA : 0 < A) {C J : ℝ} (p : ℕ) (e : I → ℝ) (he : Tendsto e l (𝓝 0))
    (hTail : ∀ᶠ i in l, μ i {ω | C*(η i)^2*(1+|Real.log (η i)|)^p+e i <
      ‖A⁻¹*X i ω-A⁻¹*Y i ω‖} ≤ ENNReal.ofReal (Real.exp (-(J*L i)))) :
    ∃ e' : I → ℝ, Tendsto e' l (𝓝 0) ∧ ∀ᶠ i in l, μ i {ω |
      C*(η i)^2*(1+|Real.log (η i)|)^p*A+e' i < ‖X i ω-Y i ω‖} ≤
      ENNReal.ofReal (Real.exp (-(J*L i))) := by
  let e' (i : I) := e i*A
  have he' : Tendsto e' l (𝓝 0) := by simpa only [zero_mul] using he.mul_const A
  refine ⟨e',he',hTail.mono fun i hi ↦ (measure_mono ?_).trans hi⟩
  intro ω hω
  change _ < ‖A⁻¹*X i ω-A⁻¹*Y i ω‖
  rw [← mul_sub,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr hA.le),← div_eq_inv_mul]
  apply (lt_div_iff₀ hA).mpr
  rw [add_mul]
  exact hω

end FixedMass
