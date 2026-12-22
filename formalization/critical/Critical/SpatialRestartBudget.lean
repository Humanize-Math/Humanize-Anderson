import Critical.SpatialRestartDepth

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
set_option synthInstance.maxHeartbeats 120000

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




local instance spatialRestartBudgetSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartBudgetBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

def rowRate (θ χ : ℝ) : ℝ := offsetGain χ/(4*(depth θ+1))

theorem rowRate_pos {χ : ℝ} (hχ : 0 < χ) (θ : ℝ) : 0 < rowRate θ χ :=
  div_pos (offset_pos hχ) (by positivity)

theorem rowRate_lt (χ θ : ℝ) : rowRate θ χ ≤ 1 := by
  unfold rowRate
  rw [div_le_iff₀ (by positivity)]
  exact (offset_le χ).trans (by have := Nat.cast_nonneg (α:=ℝ) (depth θ); linarith)

theorem row_scale (θ χ : ℝ) (A : ℝ) :
    Real.exp (2*rowRate θ χ*A)^(depth θ+1) = strip χ A := by
  rw [←Real.exp_nat_mul,strip]
  push_cast
  congr 1
  unfold rowRate
  field_simp
  ring

theorem row_expense {χ : ℝ} (hχ : 0 < χ) (θ : ℝ) (D : ℕ) :
    ∀ᶠ A in atTop, 2*(Real.exp (rowRate θ χ*A)*A^(4*D+16)) ≤ Real.exp (2*rowRate θ χ*A) := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(4*D+16)) (rowRate θ χ)
    (rowRate_pos hχ θ)).eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  filter_upwards [he] with A h
  have hh : A^(4*D+16)*Real.exp (-rowRate θ χ*A) ≤ 1/2 := by
    simpa only [Real.rpow_natCast] using h
  rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)] at hh
  rw [show 2*rowRate θ χ*A = rowRate θ χ*A + rowRate θ χ*A by ring,Real.exp_add]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [hh]) (Real.exp_pos _).le

variable {χ : ℝ}

/-- The whole propagation, including all recent offsets, stays within the
slack allowed by the rare-event estimate. -/
theorem row_restart (hχ : 0 < χ)
    (h : d.Register J j l lo D 16 a₁ (Real.exp ((u-15)*A)) X)
    (b : d.ShortRows j l lo D 16 a₁ (Real.exp ((u-15)*A)) (Real.exp (rowRate θ χ*A)) X)
    (hp : 2*(Real.exp (rowRate θ χ*A)*A^(4*D+16)) ≤ Real.exp (2*rowRate θ χ*A)) :
    d.Restarts j l lo D 15 (strip χ A*a₁) (Real.exp ((u-14)*A)) X := by
  have hk := rowRate_pos hχ θ
  have ha := s.pos
  have hg := mul_le_mul_of_nonneg_right (offset_le χ) ha.le
  refine d.short_restart h b (Real.one_le_exp_iff.mpr (by positivity)) hp
    (Real.one_le_exp_iff.mpr (by positivity)) ?_ ?_ ?_
  · rw [row_scale]
  · rw [row_scale,strip,← Real.exp_add,Real.exp_le_exp]
    linarith only [hg,ha]
  rw [row_scale,strip,← Real.exp_add,Real.exp_le_exp]
  linarith only [hg,ha]

end Board
end Gauge
end Critical.Shield.Method.Vary
