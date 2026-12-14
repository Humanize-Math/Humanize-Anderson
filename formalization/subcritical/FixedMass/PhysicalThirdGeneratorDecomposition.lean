import FixedMass.PhysicalThirdDiagonalChannel
import FixedMass.PhysicalCumulantClock
import FixedMass.PhysicalBinaryMassByArity

/-! Subtract the actual third principal profile derivative from the
ordinary generator, leaving exactly the upward and binary errors. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) thirdGeneratorFinDecEq : DecidableEq (Fin 3) := Classical.decEq _

def physicalThirdBinaryTerm {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator) (K : UnitTorus → ℂ)
    (q : Fin 3) (S : WilsonEndpointSplit q) (x : Fin 3 × Bool → UnitTorus) : ℂ :=
  endpointBinarySource (physicalBinaryDaughter (J := WilsonBlockSlot S.1) P ht V false)
    (physicalBinaryDaughter (J := WilsonBlockSlot (hierarchyRemaining q \ S.1)) P ht V true)
    K (x ∘ binaryExteriorEquiv q (Finset.mem_powerset.mp S.2))

def physicalThirdDiagonalTerm (t : ℝ) (K : UnitTorus → ℂ) (b : ℂ)
    (q : Fin 3) (S : WilsonEndpointSplit q) (x : Fin 3 × Bool → UnitTorus) : ℂ :=
  if S.1.card = 1 then endpointBinarySource (fun y ↦ b*wilsonFullHeatDiagonal t y)
    (fun y ↦ b*wilsonFullHeatDiagonal t y) K (x ∘ binaryExteriorEquiv q (Finset.mem_powerset.mp S.2))
  else 0

set_option maxHeartbeats 1300000 in
theorem physicalThirdGenerator_eq_principal_add_remainder {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m r₀ α M : ℝ} (hr₀ : 0 < r₀) (hα : 0 < α) (hα' : α < 1 / 2)
    (hM : 0 ≤ M) (s : ℝ) (V : Ω → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hB : ∀ ω, ‖V ω‖ ≤ M)
    (z : Fin 5 → UnitTorus) :
    let r := Real.exp s*r₀
    let t := α*cutoffTime r₀ s
    let ht := mul_pos hα (cutoffTime_pos hr₀ s)
    let H := cutoffHeatLog m hr₀ s
    let K := physicalResidualConnector m α (cutoffTime r₀ s)
    let b := physicalArityFullMass P ht V 2
    let E := taggedThirdCompleteEndpointOrder4.symm
    let x := Fin.cons (α := fun _ ↦ UnitTorus) 0 z ∘ E
    let R (q : Fin 3) := endpointUpwardSource (physicalUpwardDaughter P ht V q) K x +
      ∑ S : WilsonEndpointSplit q, (physicalThirdBinaryTerm P ht V K q S x-physicalThirdDiagonalTerm t K b q S x)
    ∑ q : Fin 3, physicalRelativeCumulant P ht (ordinaryGeneratorSlots V H q) E z =
      (Real.exp (-(m*r^2)) : ℂ)*b^2*physicalThirdTreeDerivativeAtHeat t (cutoffTime r₀ s) z +
        ∑ q : Fin 3, R q := by
  intro r t ht H K b E x R
  have hr : 0 < r := mul_pos (Real.exp_pos _) hr₀
  have hτ : cutoffTime r₀ s = r^2 := cutoffTime_eq_clockRadius_sq r₀ s
  have hG (q : Fin 3) : physicalRelativeCumulant P ht (ordinaryGeneratorSlots V H q) E z =
      endpointUpwardSource (physicalUpwardDaughter P ht V q) K x +
        ∑ S : WilsonEndpointSplit q, physicalThirdBinaryTerm P ht V K q S x := by
    have h := physicalGeneratorSlot_eq_upward_add_binary (m := m) P hr₀ hα hα' s hM V hV hB q x
    have hAttach : (hierarchyRemaining q).powerset.attach = (Finset.univ : Finset (WilsonEndpointSplit q)) := by
      ext S
      simp
    simpa only [physicalRelativeCumulant,x,E,H,K,hAttach,physicalThirdBinaryTerm] using h
  have hD : (∑ q : Fin 3, ∑ S : WilsonEndpointSplit q, physicalThirdDiagonalTerm t K b q S x) =
      (Real.exp (-(m*r^2)) : ℂ)*b^2*physicalThirdTreeDerivativeAtHeat t (cutoffTime r₀ s) z := by
    dsimp only [physicalThirdDiagonalTerm,t,K,x,E]
    rw [hτ]
    exact physicalThirdDiagonalBinary_eq_treeDerivative hα hα' hr m b z
  have hEach (q : Fin 3) : physicalRelativeCumulant P ht (ordinaryGeneratorSlots V H q) E z =
      (∑ S : WilsonEndpointSplit q, physicalThirdDiagonalTerm t K b q S x) + R q := by
    rw [hG]
    dsimp only [R]
    rw [Finset.sum_sub_distrib]
    abel
  simp_rw [hEach]
  rw [Finset.sum_add_distrib,hD]

end FixedMass
