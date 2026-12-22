import Critical.TangentFlowSpaceFar
import Critical.AlarmForceFactor
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpaceFormalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal

namespace Formal
open scoped Classical
open Function
variable {ι : Type} [Fintype ι]

/-- Formal linearization of the moment table. Basis vectors are random
variables under pointwise multiplication. Thus each basis evaluation is
its own Bochner mean, without claiming linearity of such means outside
the integrable subspace. -/
def table (μ : Measure Ω) : MonoidAlgebra ℂ (Random Ω) →ₗ[ℂ] ℂ :=
  (Finsupp.lift ℂ ℂ (Random Ω)) (avg μ)

local notation "atom" => MonoidAlgebra.of ℂ (Random Ω)

theorem table_atom (X : Random Ω) : table μ (atom X) = avg μ X := by
  change (Finsupp.lift ℂ ℂ (Random Ω) (avg μ)) (Finsupp.single X 1) = _
  rw [Finsupp.lift_apply,Finsupp.sum_single_index (by simp),one_smul]

theorem realize (X : ι → Random Ω) :
    finiteMomentCumulant (table μ) (fun i => atom (X i)) = uvOrderedCumulant μ X := by
  unfold finiteMomentCumulant uvOrderedCumulant
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  apply Finset.prod_congr rfl
  intro b _
  rw [← map_prod,table_atom]
  simp only [avg,Finset.prod_apply]

variable [IsProbabilityMeasure μ]

theorem unity : table μ 1 = 1 := by
  rw [← map_one (atom),table_atom,avg]
  simp

/-- This finite identity does not require boundedness of the tangent. -/
theorem split (X : ι → Random Ω) (L R : Random Ω) (i : ι) :
    uvOrderedCumulant μ (update X i (L*R)) =
      orderedCumulantSplitSource μ X i L R := by
  let Z := fun j => atom (X j)
  have he : (fun j => atom ((update X i (L*R)) j)) = update Z i (atom L * atom R) := by
    funext j
    by_cases hj : j = i
    · subst j
      rw [update_self,update_self,map_mul]
    rw [update_of_ne hj,update_of_ne hj]
  have h₁ (f : Random Ω) (S : Finset ι) :
      oneRootCumulant (table μ) (atom f) Z S = oneRootOrderedCumulant μ X f S := by
    unfold oneRootCumulant oneRootOrderedCumulant
    rw [← realize]
    congr 1
    funext j
    cases j <;> rfl
  have h₂ (S : Finset ι) :
      twoRootCumulant (table μ) (atom L) (atom R) Z S = twoRootOrderedCumulant μ X L R S := by
    unfold twoRootCumulant twoRootOrderedCumulant
    rw [← realize]
    congr 1
    funext j
    rcases j with _ | (_ | j) <;> rfl
  rw [← realize,he,finiteCumulant_updated_mul _ unity]
  unfold cumulantConnectorSource orderedCumulantSplitSource
  simp_rw [h₂,h₁]

end Formal

end Warm

end Critical.Tangent.Cubic
