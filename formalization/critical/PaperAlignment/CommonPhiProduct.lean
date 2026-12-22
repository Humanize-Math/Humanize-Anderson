import PaperAlignment.CommonPhiLaw
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiProductFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {hG : matrixCube G (1/8)} {σ t n : ℝ}

namespace Basis
theorem expectation (b : Basis G) (hσ : 0 < σ) {K : Type} [RCLike K]
    (F : b.I → ℝ → K) :
    (∫ x, ∏ i, F i (x i) ∂b.source hσ) =
      ∏ i, ∫ z : ℝ, F i z ∂gaussianReal 0 (⟨2*σ,by positivity⟩ : ℝ≥0) := by
  let μ := gaussianReal 0 (⟨2*σ,by positivity⟩ : ℝ≥0)
  exact @integral_fintype_prod_eq_prod K _ b.I _ (fun _ => ℝ) F
    (fun _ => {toMeasurableSpace:=inferInstance, volume:=μ}) (fun _ => inferInstanceAs (SigmaFinite μ))
#print axioms expectation
end Basis
end Critical.Shield.Prescribed.Phi
