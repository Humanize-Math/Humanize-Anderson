import PaperAlignment.CommonPhiConeGreen
import PaperAlignment.CommonPhiConeBudget

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiConeRespondFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Gauge.Shot (channel)
variable {κ C η : ℝ}


include hj in
theorem prepared_phase {r : ℝ} (hr : 0 < r) (ht : (τ) = r^2) :
    Decay.Prepared (h.phase j z) r Phi.coneFee := by
  let f := m.rawRule W a.grid (matrixHeat Gₐ hₐ) (⌊n⌋₊:ℝ)
  intro ψ k hs hl
  exact Phi.prepared f a.grid hₐ a.rolling_good.2.1.1 h.allowed.base z j hj m a.width ht hr
    (seed_commutes φ (Seed.copy W 0) B h.allowed.data.i h.allowed.data.c _ z) hs hl

theorem weighted_resolvent (q : Plan β) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {m : Method q.setup} {B n : ℝ} {a : Gauge W φ m B n}
      {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)} {w : Input}
      (h : PhiPlane a hₐ w) {j : ℕ} (hj : j < a.grid.k) {r : ℝ},
      0 < r → r ≤ 1 → 2*Real.pi*r ≤ 1 → a.grid.t (j+1) = r^2 →
      ∀ z, Weighted (h.inverseAt hj z) κ r (2/(10*q.setup.δ)*r^2) := by
  obtain ⟨κ,hκ,hk⟩ := cone_green (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
    Phi.coneFee_pos.le
  refine ⟨κ,hκ,?_⟩
  intro m B n a Gₐ hₐ w h j hj r hr hu hπ ht z
  let y := restore W z
  obtain ⟨hG,hs⟩ := h.allowed.phiSymbol hₐ j
  have hp : Decay.Prepared (h.phase j y) r Phi.coneFee := by
    intro ψ k hs hl
    exact h.prepared_phase hj y hr ht hs hl
  have hgap := h.decision_gap hj y
  have hR : IsDomainInverse (Local.op (matrixHeat Gₐ hₐ) (h.layer j y) (a.grid.t (j+1)))
      (h.inverseAt hj z) := by
    unfold inverseAt
    rw [← h.medium_readout hj]
    exact (h.medium y j hj).step.eqn
  rw [ht] at hgap hR
  exact hk hr hu hπ (h.stage j) y hG hₐ hs hp hgap hR

end PhiPlane
end Critical.Shield.Prescribed
