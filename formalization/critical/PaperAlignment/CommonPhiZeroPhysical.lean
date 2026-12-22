import PaperAlignment.CommonPhiZeroCap
import PaperAlignment.CommonPhiRefReady
import PaperAlignment.CommonPhiColumnLimit

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiZeroPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix Lifts Tangent.Radii
open scoped ContinuousMap
namespace AnchorSite
variable {i : Cutoff} (p : AnchorSite a i x Gₐ) {θ : ℝ} (fit : Fit n n θ) (hβ : β ≤ 1/100)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "endIndex" => Tangent.Radii.count n n θ
local notation "rad" => Tangent.Radii.radius n n θ
local notation "ρ₀" => p.interior.phiPlane p.lower p.upper p.matrix

variable {A Cₘ x₀ : ℝ} {M' : KineticMatrix} {c : ℝ}
  (u : AnchorSite a i (center i c M') Gₐ)
  (hs : Delayed.Site a A x₀ Cₘ i c Gₐ M')
local notation "η₀" => u.interior.phiPlane u.lower u.upper u.matrix

include hs in
theorem physical_peak (hA : 0 ≤ A) : u.peakCap ≤ 48*A/n := by
  obtain ⟨_,hg,hg',_,_,hh⟩ := hs
  have hc := ((u.coordinates_physical hg hg' rfl A x₀).2.1.mp hh).1.1
  refine hc.trans ((le_div_iff₀ a.pos).mpr ?_)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left u.coupling_bound (by positivity : 0 ≤ 3*A/4)).trans_eq
    (by ring)

include hs in
theorem physical_zero (hA : 0 ≤ A) {j : ℕ} (hj : j < terminalFace a)
    (hj' : j < a.grid.k) :
    (η₀).faceZero hj' ≤ 1 + 48*A/n := by
  apply PhiPlane.faceZero_le
  exact (u.below_peak hj'.le _ ((a.grid.logPoint_mono hj).trans u.arc.1)).trans
    (u.physical_peak hs hA)

include hs in
theorem physical_drift (hA : 0 ≤ A) {j : ℕ} (hj : j < terminalFace a)
    (hj' : j < a.grid.k) (v : UnitTorusL2) :
    (η₀).firstValue hj' v ≤ (η₀).faceOscillation hj' v + 48*A/n * ‖v‖^2 := by
  apply PhiPlane.first_oscillation
  exact (u.below_peak hj'.le _ ((a.grid.logPoint_mono hj).trans u.arc.1)).trans
    (u.physical_peak hs hA)

end AnchorSite
end Critical.Shield.Prescribed
