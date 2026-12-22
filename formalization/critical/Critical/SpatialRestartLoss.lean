import Critical.SpatialRestartCrude

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartLossFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartLossSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartLossBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)


local notation "crude" => Real.exp ((historyExponent m+21)*A)
local notation "small" => Real.exp (-42*A)

theorem row_ceiling_full (hk : k < endIndex) (hi : i ≤ k) (x : UnitTorus)
    (hu : ∀ z, ‖d.shortLine hk.le x z‖ ≤ (crude)) :
    ∀ᵐ z ∂ν₀, ‖d.normalizedRow hk X x z‖ ≤
      ‖d.earlierSlice hk.le hi X x z‖ + crude * ‖d.batchSize hk.le X i z‖ := by
  filter_upwards [d.row_split hk hi X,d.term_integrable hk.le X] with z hz ht
  have hh : Integrable (fun t => ∑ e ∈ d.batch hk.le i,
      ‖(d.motion hk.le X).perturb.term t e z‖) volume :=
    integrable_finset_sum _ (fun e h => (ht e (Finset.mem_filter.mp h).1).norm)
  rw [hz x]
  refine (norm_add_le _ _).trans (add_le_add le_rfl (le_trans ?_
    (mul_le_mul_of_nonneg_left (Real.le_norm_self _) (Real.exp_pos _).le)))
  rw [batchSize,←integral_const_mul]
  refine norm_integral_le_of_norm_le (hh.const_mul _) (.of_forall fun t => ?_)
  rw [Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ =>
    ((d.shortLine hk.le x z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hu z) (norm_nonneg _)))

def hiddenBatch (hk : k ≤ endIndex) (X : TangentV) (i : ℕ) (E : Set (ℕ → Ω)) (z : ℕ → Ω) :=
  (small)*‖d.batchSize hk X i z‖ + (crude)*‖E.indicator (d.batchSize hk X i) z‖

theorem hiddenBatch_bound (hk : k ≤ endIndex) (X : TangentV) (i : ℕ)
    (hn : annularGain A 128 ≤ Real.exp (13*A)) (hm : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-256*((historyExponent m+63)*A))) :
    Bound ν₀ 128 (d.hiddenBatch hk X i E) (Real.exp (-16*A)/2) := by
  have ha : Bound ν₀ 256 (d.batchSize hk X i) (Real.exp (23*A)) :=
    d.batch_total hk X i (by decide : (128:ℕ) ≠ 0) hn
  have hh := ((ha.limit (by decide : 128 ≤ 256)).norm.scale (small)).add
    (((ha.short E he).indicator hm).norm.scale (crude)) (by decide)
  refine hh.mono ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (Real.exp_pos _).le,
    ←Real.exp_add,←Real.exp_add,←Real.exp_add,
    show -42*A+23*A = -19*A by ring,
    show (historyExponent m+21)*A+(23*A+-((historyExponent m+63)*A)) = -19*A by ring,
    show -16*A = -19*A+3*A by ring,Real.exp_add]
  have hu : 4 ≤ Real.exp (3*A) := by linarith only [s.large,Real.add_one_le_exp (3*A)]
  linarith only [mul_le_mul_of_nonneg_left hu (Real.exp_pos (-19*A)).le]


end Board
end Gauge
end Critical.Shield.Method.Vary
