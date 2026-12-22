import PaperAlignment.EarlierDriftChoice
import PaperAlignment.EarlierPulseInputs

/-! Common constants for both realisations of the heat inverse and for their difference. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2400000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)

local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open RealAxis.HeatSymbol


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R M γ : ℝ} {f : UnitTorusDomain}

open Alarm.OffBall.Collar



open Tangent Tangent.Cylindrical Tangent.Even.Pieces
variable [StandardBorelSpace Ω]

open Shot.Thermal Board
structure EarlierDrift where
  L : ℝ
  κ : ℝ
  γ : ℝ
  α : ℝ
  hL : 0 < L
  hκ : 0 < κ
  hγ : 0 < γ
  hα : 0 < α

def EarlierDrift.columns (g : EarlierDrift) {i j : ℕ} (h : s.Room w)
    (hi : i ≤ j) (hj : j ≤ s.grid.k) {u t : ℝ}
    (hu : u ∈ s.grid.arc i) (ht : t ∈ s.grid.arc j)
    (R : ℝ) (y : UnitTorus) (z z' : ℕ → Ω) :=
  let b := h.contact (hi.trans hj) hu
  let a := h.contact hj ht
  let cost := g.L*A^3/b.S^2
  let err := cost*Real.exp (-(g.γ*A^2))
  let free := fun (z : ℕ → Ω) => returned a b z (normalPulse a y)
  ShellBill (warm_pos b.positive) y (Real.exp t) g.κ cost err (free z) ∧
    ShellBill (warm_pos b.positive) y (Real.exp t) g.κ cost err (free z') ∧
    ShellBill (warm_pos b.positive) y (Real.exp t) g.κ
      (cost*Real.exp (-(g.α*(R/Real.exp t)))) err (free z-free z')

def EarlierDrift.test (g : EarlierDrift) (h : s.Room w) {j : ℕ} (hj : j ≤ s.grid.k)
    {t : ℝ} (ht : t ∈ s.grid.arc j) (R : ℝ) (x : UnitTorus) (z z' : ℕ → Ω) :=
  ∀ {i : ℕ} (hi : i ≤ j) {u : ℝ} (hu : u ∈ s.grid.arc i),
    let b := h.contact (hi.trans hj) hu
    let a := h.contact hj ht
    4*b.S ≤ a.S →
    ∀ y, dist x y ≤ R/240 →
    h.Vacant z y (A^2*Real.exp t) (2*(b.S/16)) i j →
    h.Vacant z' y (A^2*Real.exp t) (2*(b.S/16)) i j →
      g.columns h hi hj hu ht R y z z'

end Room
end Gauge
end Critical.Shield.Method.Vary