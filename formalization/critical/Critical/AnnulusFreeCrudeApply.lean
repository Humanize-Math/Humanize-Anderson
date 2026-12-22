import Critical.AnnulusFreeCrudeCells
import Critical.AnnulusFreeCrudeBlocks

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeCellsApplyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

namespace Room

variable (h : s.Room w)
local instance crudeCellsApplySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance crudeCellsApplyBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel Local FreeSum Even Metric Shot
local notation "Atom" => UnitTorus × UnitTorus
variable {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}

variable {h} {ι : Type*} {μ : Measure (ℕ → Ω)} {d : ℕ}


/-- The scale of the partition agrees with the scale of the jump bound. -/
theorem LocalJump.capped_cells (hd : d ≠ 0) (hG : 0 ≤ G)
    (hr : 0 < r) (hr' : r ≤ 1) (hk : 0 < κ)
    (hh : ∀ᵐ z ∂μ, h.LocalJump n k z a κ r G) (p : Atom)
    (b : Seed.Cover r) (u : (ℕ → Ω) → Directions n)
    (hb : ∀ j, Capped μ d (fun z => crudeCell b j (u z)) Y) :
    Capped μ d (fun z => Reading.jump a z (h.jointRate (coord n) k z (u z)) p)
      (G * (packing κ * Y)) := by
  have hY := (hb (b.label 0)).pos
  refine (LocalJump.capped hd hG hh p Finset.univ b.center
    (fun j z => crudeCell b j (u z)) u (Eventually.of_forall fun z => crudeCell_sum b (u z))
    ?_ (fun j _ => hb j)).mono (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (crudeCell_weight b hr hr' hk p.1) hY) hG)
  apply Eventually.of_forall
  intro z j _ i
  filter_upwards [crudeCell_supported b j (u z) i] with y hy hn
  exact hy fun hy' => hn (Metric.closedBall_subset_closedBall (by linarith only [hr]) hy')

end Room
end Gauge
end Critical.Shield.Method.Vary
