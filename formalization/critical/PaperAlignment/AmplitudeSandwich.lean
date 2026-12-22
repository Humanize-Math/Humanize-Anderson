import PaperAlignment.AmplitudeExchange
import PaperAlignment.OrbitDomain
import Critical.AnnulusFreeShiftInverse

/-! Rotating a scalar kinetic insertion on the actual domain and
then applying the two surrounding inverses. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance amplitudeSandwichFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 830000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

open Critical.Amplitude FreeSum Pulse
variable {r : Axes} {z z' : ℕ → Ω}
namespace Shot

theorem increment_matrix {v : State} {u : ℝ} (hv : v.2.2 = u • scalarLine) :
    G v = Amplitude.principal (1+u) := by
  rw [← state_matrix 0 0]
  ext i j
  change _ + v.2.2 (index i j) = (1:KineticMatrix) i j + ((1+u-1) • scalarLine) (index i j)
  rw [hv,add_sub_cancel_left]

theorem sandwich_rotation (a : Contact (ℕ → Ω) β) (v : State) {D E : UnitTorusOperator}
    {u : ℝ} (hv : v.2.2 = u • scalarLine)
    (hG : ∀ f, a.G z' (r.pull f) = r.pull (a.G z f))
    (hD : ∀ f, E (r.pull f) = r.pull (D f))
    (f : UnitTorusL2) :
    sandwich a z' v E (r.pull f) = r.pull (sandwich a z v D f) := by
  have hk (g) : insertion a z' v (r.pull g) = r.pull (insertion a z v g) := by
    change kineticJet v (lift a z' (r.pull g)) = r.pull (kineticJet v (lift a z g))
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    have hu : matrixSymbol 1 (r.act k) = matrixSymbol 1 k := by
      simpa only [Amplitude.principal,one_smul] using principal_invariant r 1 k
    rw [repr_pull,kineticJet_repr,kineticJet_repr,lift_eq,lift_eq,hG,
      repr_pull,increment_matrix hv,principal_invariant,hu]
  simp only [sandwich,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.add_apply,map_smul,map_add,hG,hD,hk]

end Shot
end Gauge
end Critical.Shield.Method.Vary
