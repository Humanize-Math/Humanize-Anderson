import Critical.TangentDuoPanelStop
import Critical.SpatialRestartMacroTerminal
import Critical.SpatialFourthCalibrate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance routePanelCellFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance routePanelCellSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance routePanelCellBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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



open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}

local notation "Z₀" => ℕ → Ω
variable {f r : ℕ}

local notation "Rₗ" => m.dependency*(⌊A⌋₊:ℝ)*Real.sqrt (s.grid.t (l+1))

theorem panel_move_local (hd : DecisionJets W φ m B) (X : Column) (a : ℝ)
    (hk : k ≤ j+1) (hl : l < s.grid.k) (hn : 1 ≤ (⌊A⌋₊:ℝ))
    (hp : RateProbes s K) (hD : 0 ≤ D)
    (hr : b.TerminalRadii (j+1) k l r (Rₗ)) (x : UnitTorus) :
    ∀ᵐ z ∂ν₀, h.frozenGood l z →
      ‖(h.frozenLinear hl hp z x).comp (h.frozenNoise (π₁) l z)‖ ≤ D →
      b.panelMove j k l X a z x ≤ D * (|a| *b.hitSum (j+1) X k r x z) := by
  filter_upwards [b.spot_remainder X hk hr x, h.vector_support (π₁) hl hn,
    b.slice_bound (j+1) X k r x] with z hz ht hb
  intro hs hcost
  let T := (h.frozenLinear hl hp z x).comp (h.frozenNoise (π₁) l z)
  let Y := b.heatSlice (j+1) X k r x z
  let V := (b.terminalMotion (j+1) X).perturb.average volume z
  let F := (b.terminalMotion k X).perturb.average volume z
  have he : T (V - F - Y) = 0 := ht hs _ x hz
  have hr' : T (F-V) = -T Y := by
    rw [map_sub,map_sub,sub_eq_zero] at he
    rw [map_sub,←he]
    abel
  have heq : ∀ U : Op, (a:ℂ) • U = a • U := by
    intro U
    refine ContinuousLinearMap.ext fun f => ?_
    simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
  have hw : b.panelMove j k l X a z x = ‖T (a • (F-V))‖ := by
    unfold panelMove T
    rw [heq,ContinuousLinearMap.comp_apply,(hd h hl.le).2.2,map_smul,map_sub]
    rfl
  rw [hw,map_smul,hr',_root_.norm_smul,Real.norm_eq_abs,norm_neg,mul_left_comm D]
  exact mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right hcost (norm_nonneg Y)).trans
      (mul_le_mul_of_nonneg_left hb hD))) (abs_nonneg _)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_index_span (hj : j < b.grid.part.count) (hl : l ∈ b.faces j)
    (hi : i < l) (ht : s.grid.t (l+1) ≤ A^o*s.grid.t (i+1))
    (hθ : θ ≤ 1) (hA : 1 ≤ Real.log A) :
    s.grid.logPoint (l+1) ≤ b.grid.atTime (b.panelIndex j i) + (o+2:ℕ)*Real.log A := by
  let k := b.panelIndex j i
  have h₀ : k < b.grid.part.count := (b.panel_index_base j i).1.trans_lt hj
  have h₁ : b.grid.atTime (k+1)-b.grid.atTime k ≤ θ*Real.log A+1 := by
    rw [FlatGrid.atTime, FlatGrid.atTime, min_eq_left (show k+1 ≤ endIndex from h₀),
      min_eq_left h₀.le]
    exact (b.grid.part.widths k h₀).2
  have h₂ : s.grid.logPoint (i+1) ≤ b.grid.atTime (k+1) :=
    b.panel_index_after hl hi
  have hℓ : l+1 ≤ s.grid.k := (Finset.mem_Ico.mp hl).2.trans_le (s.flat_shot b.grid (j+1)).bound
  have he₁ : i+1 ≤ s.grid.k := (Nat.succ_le_succ hi.le).trans hℓ
  rw [Mesh.logPoint,min_eq_left he₁,Real.log_sqrt (s.grid.pos _).le] at h₂
  rw [Mesh.logPoint,min_eq_left hℓ,Real.log_sqrt (s.grid.pos _).le]
  have hu := Real.log_le_log (s.grid.pos _) ht
  rw [Real.log_mul (pow_pos s.pos _).ne' (s.grid.pos _).ne',Real.log_pow] at hu
  push_cast
  change _ ≤ b.grid.atTime k + _
  linarith only [hA,hu,h₁,h₂,mul_le_mul_of_nonneg_right hθ (zero_le_one.trans hA),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) o) (zero_le_one.trans hA)]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

