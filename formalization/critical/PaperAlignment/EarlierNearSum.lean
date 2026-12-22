import PaperAlignment.EarlierNearCells

/-! Velocity decomposition on an arbitrary spatial cover at the true observation radius. -/

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance iEarlierNearSumMeasurable : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance iEarlierNearSumBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel Local FreeSum Even Metric Shot
local notation "Atom" => UnitTorus × UnitTorus
variable {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}

variable {h} {ι : Type*} {μ : Measure (ℕ → Ω)} {d : ℕ}



variable {α : Type*} [MeasurableSpace α] {ρ : Measure α}


theorem motion_supported (hr : 0 < r) (b : Seed.Cover r) (i : Fin b.n)
    (u : Directions n) (l : Fin n) :
    Supported (crudeCell b i u l) (closedBall (b.center i) (2*r)) := by
  filter_upwards [crudeCell_supported b i u l] with y hy hn
  exact hy fun hy' => hn (Metric.closedBall_subset_closedBall (by linarith only [hr]) hy')

theorem motion_split (b : Seed.Cover r) (h : s.Room w) (k : ℕ) (z : ℕ → Ω)
    (a : Contact (ℕ → Ω) β) (u : Directions n) (p : Atom) :
    Reading.jump a z (h.jointRate (coord n) k z u) p =
      ∑ i, Reading.jump a z (h.jointRate (coord n) k z (crudeCell b i u)) p := by
  conv_lhs => rw [←crudeCell_sum b u]
  simp only [Reading.jump,map_sum,ContinuousLinearMap.sum_apply,inner_sum,Finset.mul_sum]

theorem motion_sep (hd : d ≠ 0) (hG : 0 ≤ G)
    (hr : 0 < r) (hr' : r ≤ 1) (hk : 0 < κ)
    (hh : ∀ᵐ z ∂μ, h.GlobalJump n k z a κ r G ∧ h.LocalJump n k z a κ r G)
    (p : Atom) (b : Seed.Cover r) (u : (ℕ → Ω) → Directions n)
    (hb : ∀ j, Capped μ d (fun z => crudeCell b j (u z)) Y) :
    Capped μ d (fun z => Reading.jump a z (h.jointRate (coord n) k z (u z)) p)
      ((G*Real.exp (-κ*(dist p.1 p.2/r))) * (packing (κ/2) * Y)) := by
  refine motion_cells_cost (b:=b) hd (by positivity) hr hr' (by positivity) p.1
    (fun i z => crudeCell b i (u z)) hb ?_
  filter_upwards [hh] with z hz
  rw [motion_split b h]
  rw [Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    motion_gradient_pair hG hz.1 hz.2 p _ _ (motion_supported hr b i (u z)))

end Room
end Gauge
end Critical.Shield.Method.Vary