import PaperAlignment.StayPhysical

/-! The scalar d multiplies the full bare operator in Sections T:tests–T:endtests.
In the ten-coordinate convention this replaces (c,g,I) by (dc,dg,dI). -/
noncomputable section
namespace Critical.Amplitude
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 760000

variable {d c g q : ℝ}

def principal (d : ℝ) : KineticMatrix := d • (1 : KineticMatrix)

theorem principal_symm (d : ℝ) (i j : Fin 4) :
    principal d i j = principal d j i := by
  simp only [principal,Matrix.smul_apply,Matrix.one_apply,eq_comm]

theorem cube_iff (d ε : ℝ) :
    matrixCube (principal d) ε ↔ |d-1| ≤ ε := by
  constructor
  · intro h
    simpa [principal] using h 0 0
  intro h i j
  by_cases he : i = j
  · subst j
    simpa [principal] using h
  · simpa [principal,Matrix.one_apply,he] using (abs_nonneg _).trans h

theorem principal_form (d : ℝ) (x : Coordinates 4) :
    matrixForm (principal d) x = d * squareSum x := by
  rw [← matrixForm_one]
  simp only [matrixForm,principal,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem principal_shift (d : ℝ) (h : matrixCube (principal d) (1/8))
    (u : UnitTorusDomain) :
    (matrixKinetic (principal d) h).D u =
      (d:ℂ) • bareDomainOperator 1 u + (1-(d:ℂ)) • (u : UnitTorusL2) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  simp only [matrixKinetic_repr,bareDomainOperator_repr,map_add,map_smul,lp.coeFn_add,
    lp.coeFn_smul,Pi.smul_apply,Pi.add_apply,smul_eq_mul,← matrixSymbol_one,
    matrixSymbol,principal_form,matrixForm_one,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_one]
  ring

def cutoff (i : Cutoff) (hd : 0 < d) : Cutoff where
  ε := i.ε
  strength := d * i.strength
  positive := i.positive
  small := i.small
  coupling_pos := mul_pos hd i.coupling_pos

theorem cutoff_coupling (i : Cutoff) (hd : 0 < d) :
    coupling (cutoff i hd).strength (cutoff i hd).ε = d * coupling i.strength i.ε := by
  simp only [coupling,cutoff,mul_div_assoc]

#print axioms principal_shift
end Critical.Amplitude
