import PaperAlignment.CommonPhiPriorRestore
import PaperAlignment.CommonPhiPriorMoment

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPriorTransferFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



/-- Only the original Gaussian coordinates are present. The event and
the observation both stop at the indicated earlier index. -/
def PhysicalUpper (k : ℕ) (D J : ℝ) (M : ℕ) (ha : 0 < α)
    (l : Direct.List) (E : ℕ → ℕ → ℝ) : Prop :=
  ∀ j < k, ∀ hj : j < a.grid.k, ∀ i : Fin (a.grid.tiles j).n,
    ∀ r ≤ M, ∀ u ≤ M, u+1 ≤ j →
      let S := restore W ⁻¹' h.safe (j-(u+1))
      let X := h.probeExcess ha J l hj i r u ∘ restore W
      (P₀).real Sᶜ ≤ Real.exp (-(D+2)*n) →
      (P₀).real (S ∩ {z | E r u + 1/((M:ℝ)+1) < X z}) ≤
        Real.exp (-(D+14)*n)

def PhysicalMoments (k : ℕ) (D J : ℝ) (M : ℕ) (ha : 0 < α)
    (l : Direct.List) (E : ℕ → ℕ → ℝ) : Prop :=
  ∀ j < k, ∀ hj : j < a.grid.k, ∀ i : Fin (a.grid.tiles j).n,
    ∀ r ≤ M, ∀ u ≤ M, u+1 ≤ j →
      let S := restore W ⁻¹' h.safe (j-(u+1))
      let X := h.probeExcess ha J l hj i r u ∘ restore W
      (P₀).real Sᶜ ≤ Real.exp (-(D+2)*n) →
      RestrictedMoment (P₀) S X M (E r u) (-(D+14)*n)

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem physical_tail (hM : h.PhysicalMoments k D J M ha l E) :
    h.PhysicalUpper k D J M ha l E := by
  intro j hj hj' i r hr u hu hju S X hp
  exact moment_tail ((h.probe_measurable hj' ha J l i r u).comp (restore_measurable W))
    (hM j hj hj' i r hr u hu hju hp)

theorem physical_stopped (hP : h.PhysicalUpper k D J M ha l E) :
    h.StoppedUpper k D J M ha l E := by
  intro j hj hj' i r hr u hu hju S hp
  have hh := h.phiRestoredRisk ((Nat.sub_le j (u+1)).trans hj'.le)
  exact (h.restored_excess hj' ha J l i r u (E r u + 1/((M:ℝ)+1))).symm.trans_le
    (hP j hj hj' i r hr u hu hju (hh.trans_le hp))

end PhiPlane
end Critical.Shield.Prescribed
