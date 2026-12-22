import Critical.TangentDuoRouteTerm
import Critical.SpatialRestartMacroSensor
import Critical.OriginMassSlope
import Critical.AnnulusFrozenTrade

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance routePanelSecondFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}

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



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance routePanelSecondSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance routePanelSecondBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}


def corner (i : ℕ) := let p := s.flat_shot b.grid i; h.contact p.bound p.arc

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem corner_time (i : ℕ) : (b.corner i).S = (b.grid.scale i)^2 := by
  change Real.exp (- -b.grid.atTime i)^2 = Real.exp (b.grid.atTime i)^2
  rw [neg_neg]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem corner_small (i : ℕ) : (b.corner i).S ≤ 1 :=
  by
    rw [b.corner_time]
    have hl := (b.grid.interval i).2.trans (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr q.beta.le) s.pos.le)
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr hl)

def faces (i : ℕ) := Finset.Ico ((level) i) ((level) (i+1))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem faces_count (i : ℕ) : ((b.faces i).card:ℝ) ≤ q.setup.loss.K*A := by
  refine le_trans (b:=(s.grid.k:ℝ)) ?_ s.grid.count
  rw [faces,Nat.card_Ico]
  exact Nat.cast_le.mpr ((Nat.sub_le _ _).trans (s.flat_shot b.grid (i+1)).bound)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem faces_radius (hr : Regime C A θ) (hi : i < b.grid.part.count)
    (hl : l ∈ b.faces i) :
    Real.sqrt (b.corner (i+1)).S ≤ A*Real.sqrt (s.grid.t (l+1)) := by
  rw [b.corner_time,Real.sqrt_sq (show 0 ≤ b.grid.scale (i+1) from (Real.exp_pos _).le)]
  have hl' : l+1 ≤ s.grid.k := (Finset.mem_Ico.mp hl).2.trans_le (s.flat_shot b.grid (i+1)).bound
  have ha := b.grid.fit.positive
  have hh : b.grid.scale i ≤ Real.sqrt (s.grid.t (l+1)) := by
    have hu : b.grid.atTime i ≤ s.grid.logPoint (l+1) := (s.flat_shot b.grid i).arc.2.trans
      (s.grid.logPoint_mono (Nat.succ_le_succ (Finset.mem_Ico.mp hl).1))
    rw [Mesh.logPoint,min_eq_left hl'] at hu
    exact (Real.le_log_iff_exp_le (Real.sqrt_pos.mpr (s.grid.pos (l+1)))).mp hu
  have hm : (A^θ)^2 ≤ A := by
    rw [←Real.rpow_mul_natCast s.pos.le]
    exact (Real.rpow_le_rpow_of_exponent_le ha.le
      (show θ*(2:ℕ) ≤ (1:ℝ) by push_cast;linarith only [hr.short])).trans_eq (Real.rpow_one _)
  have he : 0 < b.grid.scale i := Real.exp_pos _
  exact ((div_le_iff₀ he).mp ((b.grid.bounds hr hi).2.2.trans hm)).trans
    (mul_le_mul_of_nonneg_left hh s.pos.le)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem faces_cost (hr : Regime C A θ) (hi : i < b.grid.part.count)
    (hl : l ∈ b.faces i) :
    (b.corner (i+1)).S * Shot.priceAt s l ≤ q.setup.M*A^2 := by
  have ht := s.grid.pos (l+1)
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) (b.faces_radius hr hi hl) 2
  rw [mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt (b.corner (i+1)).positive.le] at hh
  rw [Shot.priceAt,←mul_div_assoc,div_le_iff₀ ht, mul_comm _ q.setup.M,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh q.setup.nonneg


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

