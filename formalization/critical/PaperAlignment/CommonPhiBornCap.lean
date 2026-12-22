import PaperAlignment.CommonPhiBornZero
import Critical.BornMean

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiBornCapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open Micro
local notation "f₀" => Mass.unitVector


open Outer

open Trajectory.FirstContact.Born
variable {i : Cutoff} {Q : KineticMatrix} {g T r p : ℝ} (hQ : matrixCube Q (1/8))
variable {c e D₀ : ℝ} (hj₀ : j ≤ a.grid.k) (u : a.grid.arc j)
local notation "F₀" => h.faceValue hj₀ u
local notation "r₀" => time (-u.val)
local notation "g₀" => coupling i.strength i.ε
variable (hp : (h.faceValue hj₀ u).bare.ref.D = (matrixKinetic Q hQ).D)
local notation "y₀" => Exposure.physicalContact (h.faceValue hj₀ u) hQ hp

open Trajectory (probeValue)

theorem adjusted_bound :
    ∃ C ≥ 0, ∀ z, ‖(y₀).b.V z‖ ≤ C := by
  let S := Exposure.screenShift hₐ hQ (-u.val)
  refine ⟨q.setup.potential/a.startTime + ‖S‖,add_nonneg
    (div_nonneg q.setup.bound a.startTime_pos.le) (norm_nonneg _),fun z => ?_⟩
  exact (norm_add_le (h.phase j (restore W z)) S).trans (add_le_add
    (h.allowed.phiBounded hₐ hj₀ (restore W z)) le_rfl)

theorem adjusted_cap :
    h.capValue hj₀ u = r₀ * (∫ z, probeValue (y₀).field 0 z ∂(P₀)).re := by
  obtain ⟨C,hC,hb⟩ := h.adjusted_bound hQ hj₀ u hp
  have hi := (diagonal_int 0 y₀ hC hb (Seed.product P)).1
  let R := (F₀).resolved
  have hr : Integrable R (P₀) := h.face_integrable hj₀ u
  have he : (∫ z, probeValue (y₀).field 0 z ∂(P₀)).re =
      ∫ z, (probeValue (y₀).field 0 z).re ∂(P₀) := (integral_re (𝕜:=ℂ) hi).symm
  rw [h.cap_drift_eq,he]
  change r₀ * driftRate r₀ (∫ z, R z ∂(P₀)) = _
  rw [←Micro.drift_mean hr]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  exact (F₀).adjusted_readout hQ hp z

end PhiPlane
end Critical.Shield.Prescribed
