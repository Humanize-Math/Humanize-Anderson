import PaperAlignment.CommonPhiPriorChain
import PaperAlignment.CommonPhiDelayedBank

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPriorDelayedColumnFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}

variable [Nonempty Ω]

/-- At each selected layer this uses only one fixed smooth input to
the screened inverse. Its differential part is evaluated at the true
matrix. The heat correction uses the prescribed reference. -/
def columnReading (ha : 0 < α) (J : ℝ) (l : Direct.List) (hj : j < a.grid.k)
    (i : Fin (a.grid.tiles j).n) (r u : ℕ) (z : ℕ → Ω) : ℝ :=
  let k := j-(u+1)
  let hk := (Nat.sub_le j (u+1)).trans_lt hj
  let f := (l.probe r).asLp
  let x := h.heatProbe ha l hj i r u (Classical.arbitrary (Space Ω))
  let t := a.grid.t (k+1)
  let D := Alarm.diagonal (α₀) (h.stage k).ref t x
  columnValue t ((δ₀)*Shadow.weight (δ₀) m.H J) (J*‖f‖^2)
    x D ((h.preFace hk).resolved (restore W z))

theorem column_as_excess (ha : 0 < α) (J : ℝ) (l : Direct.List)
    (i : Fin (a.grid.tiles j).n) (r u : ℕ) (z : ℕ → Ω) :
    h.columnReading ha J l hj i r u z = h.probeExcess ha J l hj i r u (restore W z) :=
  (h.probe_column hj (restore W z) ha J l i r u (Classical.arbitrary (Space Ω))).symm

theorem column_measured (ha : 0 < α) (J : ℝ) (l : Direct.List)
    (i : Fin (a.grid.tiles j).n) (r u : ℕ) :
    Measurable (h.columnReading ha J l hj i r u) := by
  have he : h.columnReading ha J l hj i r u =
      h.probeExcess ha J l hj i r u ∘ restore W := funext (h.column_as_excess hj ha J l i r u)
  rw [he]
  exact (h.probe_measurable hj ha J l i r u).comp (restore_measurable W)

def priceAtDelay (_r d : ℕ) : ℝ := 1/((d:ℝ)+1)

/-- The requested accuracy depends on the nominal index only. The actual
layers can be placed arbitrarily far before the observation. -/
def DelayTail (k : ℕ) (D J : ℝ) (ha : 0 < α)
    (l : Direct.List) (r d : ℕ) (U : Finset ℕ) : Prop :=
  ∀ j < k, ∀ hj : j < a.grid.k, ∀ i : Fin (a.grid.tiles j).n,
    (∀ u ∈ U, u+1 ≤ j) →
      let S := restore W ⁻¹' h.safe (j-(d+1))
      (P₀).real Sᶜ ≤ Real.exp (-(D+2)*n) →
      (P₀).real (S ∩ {z | ∀ u ∈ U, priceAtDelay r d < h.columnReading ha J l hj i r u z}) ≤
        Real.exp (-(D+14)*n)

theorem delayed_joint {U : ℕ → ℕ → Finset ℕ}
    (hD : ∀ r ≤ M, ∀ d ≤ M, h.DelayTail k D J ha l r d (U r d)) :
    h.PhysicalJoint k D J M ha l priceAtDelay U := by
  intro j hj hj' i r hr d hd hju S hs
  have he : restore W ⁻¹' h.bankEvent ha J l hj' i r (priceAtDelay r d) (U r d) =
      {z | ∀ u ∈ U r d, priceAtDelay r d < h.columnReading ha J l hj' i r u z} := by
    ext z
    simp only [Set.mem_preimage,bankEvent,Set.mem_setOf, h.column_as_excess hj']
  rw [he]
  exact hD r hr d hd j hj hj' i hju hs

end PhiPlane
end Critical.Shield.Prescribed
