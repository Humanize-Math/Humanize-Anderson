import PaperAlignment.CommonPrescribedTested
import PaperAlignment.CommonPrescribedStripMeasured
import PaperAlignment.CommonPrescribedRay
import PaperAlignment.CommonPrescribedSync

/-! A conditional direction theorem for an actual broad principal
matrix and a prescribed reference. All trials use the same test-free
terminal system. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedDirectionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 250000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P
local notation "Q₀" => normalProduct (Seed.product P)

open Tangent.Match Lifts
variable {Γ I U : Type} [MeasurableSpace Γ] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [CompleteSpace U] {ν : Measure Γ} [IsFiniteMeasure ν]

def coefficient (G : KineticMatrix) := TwoLoop.Return.d₀ / Real.sqrt G.det

theorem anchor_direction {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (d : ℕ) :
    ∀ᶠ n in atTop, ∀ {s : ℝ}, s ≤ 1/100*n →
    ∀ {a : Gauge W φ m B n} {L : ℝ} {x : State}
      (h : Interior a L x) {j : ℕ} (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)
      {Gₐ : KineticMatrix} (hₐ : matrixCube Gₐ (1/8)) {ρ θ : ℝ}
      (hρ : 0 < ρ), ρ < 1/32 →
    ∀ {T : Readings MatrixData},
    Chain T C (coefficient Gₐ) n θ x.2.1 →
    (∀ X, Ends T C (coefficient Gₐ) n θ x.2.1 X →
      Nonempty (Exposure.BatchTrial Q₀ (h.path hₐ hj hs (velocity n θ X)) ν I U
        (velocity n θ X) hρ (q.setup.potential/a.startTime) E n
        (T.D (Tangent.Radii.count n n θ) X) ((n^d)⁻¹))) →
    ∃ X, Ends T C (coefficient Gₐ) n θ x.2.1 X ∧
      ∀ f : UnitTorusL2, ‖f‖ ≤ E →
      let p := h.path hₐ hj hs (velocity n θ X)
      Filter.limsup (fun t => dist ((p t).average Q₀ ((n^d)⁻¹) f)
        ((p 0).average Q₀ ((n^d)⁻¹) f) / |t|) (𝓝[≠] 0) ≤ 2 * Real.exp (-n/10) := by
  filter_upwards [Exposure.batch_test (ν := ν) (I := I) (U := U) (P := Q₀)
    (show 0 ≤ 4*(1+C) by positivity) hE d] with n he
  intro s ht a L x h j hj hs Gₐ hₐ ρ θ hρ hr T c b
  obtain ⟨X,hX⟩ := c.resolve
  obtain ⟨tr⟩ := b X hX
  refine ⟨X,hX,he ht hρ hr _ (h.path_symbol hₐ hj hs _) ?_ ?_ hX.final tr⟩
  · rw [h.path_zero]
    exact h.allowed.bounded hₐ hj
  rw [h.path_zero]
  exact h.allowed.strong_view hₐ hj hs

#print axioms anchor_direction
end Critical.Shield.Prescribed
