import FixedMass.PhysicalFiniteModeCovariance
import FixedMass.PhysicalTerminalMovingModeSum

/-! The exact finite weighted second cumulant survives the moving cutoff
by dominated convergence of the signed covariance series. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalMovingCovarianceSum_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalFourierCovarianceSummand {J : Type*}
    (tests : J → PhysicalFourierComponent) (w : J → ℝ)
    (C : (Fin 2 → J) → (Fin 2 → Fin 2) → ℂ) (z : (J × J) × (Fin 2 → Fin 2)) : ℂ :=
  let a := ![z.1.1,z.1.2]
  physicalFourierSignWeight tests w a z.2 * C a z.2

theorem physicalFourierCovarianceSum_eq_finset {J : Type*} (s : Finset J)
    (tests : J → PhysicalFourierComponent) (w : J → ℝ)
    (C : (Fin 2 → J) → (Fin 2 → Fin 2) → ℂ) :
    (∑ a : Fin 2 → ↥s, ∑ b : Fin 2 → Fin 2,
       physicalFourierSignWeight (tests ∘ Subtype.val) (w ∘ Subtype.val) a b * C (Subtype.val ∘ a) b) =
      ∑ z ∈ (s.product s).product (Finset.univ : Finset (Fin 2 → Fin 2)),
        physicalFourierCovarianceSummand tests w C z := by
  classical
  rw [← (finTwoArrowEquiv ↥s).symm.sum_comp (fun a ↦
    ∑ b : Fin 2 → Fin 2, physicalFourierSignWeight (tests ∘ Subtype.val) (w ∘ Subtype.val) a b *
      C (Subtype.val ∘ a) b)]
  rw [Fintype.sum_prod_type]
  have hR : (∑ z ∈ (s.product s).product (Finset.univ : Finset (Fin 2 → Fin 2)),
      physicalFourierCovarianceSummand tests w C z) =
      ∑ z ∈ s.product s, ∑ b : Fin 2 → Fin 2, physicalFourierCovarianceSummand tests w C (z,b) :=
    Finset.sum_product _ _ _
  have hR' : (∑ z ∈ s.product s, ∑ b : Fin 2 → Fin 2, physicalFourierCovarianceSummand tests w C (z,b)) =
      ∑ z ∈ s, ∑ j ∈ s, ∑ b : Fin 2 → Fin 2, physicalFourierCovarianceSummand tests w C ((z,j),b) :=
    Finset.sum_product _ _ _
  rw [hR,hR']
  let Z (a b : J) := ∑ c : Fin 2 → Fin 2, physicalFourierCovarianceSummand tests w C ((a,b),c)
  calc
    _ = ∑ a : ↥s, ∑ b : ↥s, Z a b := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      have hA : Subtype.val ∘ (finTwoArrowEquiv ↥s).symm (a,b) = (![a.1,b.1] : Fin 2 → J) := by
        funext i
        fin_cases i <;> rfl
      rw [hA]
      rfl
    _ = ∑ a ∈ s, ∑ b : ↥s, Z a b := Finset.sum_finset_coe (fun a : J ↦ ∑ b : ↥s, Z a b) s
    _ = _ := Finset.sum_congr rfl fun j _ ↦ Finset.sum_finset_coe (Z j) s

set_option maxHeartbeats 1600000 in
theorem tendsto_physicalFiniteModeObservation_second_moving
    {ι J : Type*} {Ξ : ι → Type*} [∀ i, MeasurableSpace (Ξ i)] (μ : ∀ i, Measure (Ξ i))
    [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} (t g : ι → ℝ) (ht : ∀ i, 0 < t i)
    (V : ∀ i, Fin 2 → Ξ i → UnitTorusOperator) (s : ι → Finset J) (tests : J → PhysicalFourierComponent)
    (w : J → ℝ) [∀ i, Inhabited ↥(s i)]
    (hV : ∀ᶠ i in l, ∀ᵐ p ∂μ i, ∀ j f, unitTorusL2Conjugation (V i j p f) = V i j p (unitTorusL2Conjugation f))
    (hLp : ∀ᶠ i in l, ∀ j,
      MemLp (fun z : (UnitTorus × UnitTorus) × Ξ i ↦ physicalHeatSmoothedKernel (ht i) (V i j z.2) z.1)
        2 (((volume : Measure UnitTorus).prod volume).prod (μ i)))
    (C : (Fin 2 → J) → (Fin 2 → Fin 2) → ℂ) (E : (J × J) × (Fin 2 → Fin 2) → ℝ) :
    let c (i : ι) (a : Fin 2 → J) (b : Fin 2 → Fin 2) := uvOrderedCumulant (μ i) (fun j p ↦ (g i : ℂ)⁻¹ *
      torusOperatorKernelCoeff (V i (tests (a j)).species p)
        (physicalFourierSignArray tests a b j).1 (physicalFourierSignArray tests a b j).2)
    (∀ a b, Tendsto (fun i ↦ c i a b) l (𝓝 (C a b))) →
    (∀ j, ∀ᶠ i in l, j ∈ s i) → (∀ z, 0 ≤ E z) → Summable E →
    (∀ᶠ i in l, ∀ z ∈ ((s i).product (s i)).product (Finset.univ : Finset (Fin 2 → Fin 2)),
      ‖physicalFourierCovarianceSummand tests w (c i) z‖ ≤ E z) →
    Tendsto (fun i ↦ realTestedCumulant (μ i) (physicalFiniteModeObservation (V i) (g i)
      (tests ∘ (Subtype.val : ↥(s i) → J)) (w ∘ Subtype.val)) 2) l
      (𝓝 (∑' z, physicalFourierCovarianceSummand tests w C z).re) := by
  intro c hC hCover hE hSum hBound
  let S (i : ι) := ((s i).product (s i)).product (Finset.univ : Finset (Fin 2 → Fin 2))
  have hCover' (z : (J × J) × (Fin 2 → Fin 2)) : ∀ᶠ i in l, z ∈ S i := by
    filter_upwards [hCover z.1.1,hCover z.1.2] with i h₁ h₂
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h₁,h₂⟩,Finset.mem_univ _⟩
  have hLim (z : (J × J) × (Fin 2 → Fin 2)) :
      Tendsto (fun i ↦ physicalFourierCovarianceSummand tests w (c i) z) l
        (𝓝 (physicalFourierCovarianceSummand tests w C z)) :=
    (hC ![z.1.1,z.1.2] z.2).const_mul _
  have h := tendsto_finset_sum_of_modewise_summable_eventual S _ _ E hE hSum hBound hCover' hLim
  refine (Complex.continuous_re.continuousAt.tendsto.comp h).congr' ?_
  filter_upwards [hV,hLp] with i hVi hLpi
  have hEq := realTestedCumulant_two_physicalFiniteModeObservation_eq (P := μ i) (g := g i)
    (ht i) (V i) (tests ∘ (Subtype.val : ↥(s i) → J)) (w ∘ Subtype.val) hVi hLpi
  change _ = ∑ a : Fin 2 → ↥(s i), ∑ b : Fin 2 → Fin 2,
    physicalFourierSignWeight (tests ∘ Subtype.val) (w ∘ Subtype.val) a b * c i (Subtype.val ∘ a) b at hEq
  rw [physicalFourierCovarianceSum_eq_finset (s i) tests w (c i)] at hEq
  exact (congrArg Complex.re hEq).symm

end
end FixedMass
