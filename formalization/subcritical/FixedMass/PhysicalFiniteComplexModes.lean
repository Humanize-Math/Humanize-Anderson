import FixedMass.PhysicalTerminalFiniteModeTests

/-! Encoding a complex Fourier weighted real phase by actual finite
real and imaginary component tests, including the empty support. -/

open Function MeasureTheory PAM4D
open scoped BigOperators FixedMass

noncomputable section
namespace FixedMass

local instance physicalFiniteComplexModes_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalFiniteComplexComponent (species : Fin 2) {s : Finset (Grid 4 × Grid 4)} :
    Option (↥s × Bool) → PhysicalFourierComponent
  | none => ⟨species,false,0,0⟩
  | some (j,b) => ⟨species,b,j.1.1,j.1.2⟩

def physicalFiniteComplexWeight {s : Finset (Grid 4 × Grid 4)} (c : Grid 4 × Grid 4 → ℂ) :
    Option (↥s × Bool) → ℝ
  | none => 0
  | some (j,b) => if b then -(c j.1).im else (c j.1).re

theorem physicalFiniteModeObservation_complexWeight {Ω : Type*}
    (V : Fin 2 → Ω → UnitTorusOperator) (g : ℝ) (species : Fin 2)
    (s : Finset (Grid 4 × Grid 4)) (c : Grid 4 × Grid 4 → ℂ) (p : Ω) :
    physicalFiniteModeObservation V g (physicalFiniteComplexComponent species (s := s))
      (physicalFiniteComplexWeight c) p =
      (∑ j ∈ s, c j*((g : ℂ)⁻¹ * torusOperatorKernelCoeff (V species p) j.1 j.2)).re := by
  classical
  let Z (j : Grid 4 × Grid 4) := (g : ℂ)⁻¹ * torusOperatorKernelCoeff (V species p) j.1 j.2
  unfold physicalFiniteModeObservation
  rw [Fintype.sum_option]
  simp only [physicalFiniteComplexWeight,zero_mul,zero_add]
  rw [Fintype.sum_prod_type,Complex.re_sum]
  have h (j : ↥s) :
      (∑ b : Bool, (if b then -(c j.1).im else (c j.1).re) *
        physicalFourierComponentValue V g (physicalFiniteComplexComponent species (some (j,b))) p) =
        (c j.1 * Z j.1).re := by
    simp only [Fintype.sum_bool,physicalFiniteComplexComponent,physicalFourierComponentValue,modeComponentValue,
      Z,if_true,Bool.false_eq_true,if_false,Complex.mul_re]
    ring
  simp only [h]
  exact Finset.sum_attach s (fun j ↦ (c j*Z j).re)

end FixedMass
