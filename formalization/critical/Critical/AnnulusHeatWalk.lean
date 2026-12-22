import Critical.AnnulusHeatGrid

/-! T:Z on the complete raw Gaussian channels, read in the physical potential. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularHeatWalkFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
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

namespace Board
variable (b : Board s w N θ C) {k : ℕ}
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r" => Tangent.Radii.radius N A θ
local notation "h₀" => b.room.self_of_nhds
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "r₀" => Tangent.Radii.radius N A θ 0
open scoped ENNReal
open Trajectory (direction)
local notation "TangentV" => Tangent.Match.Velocity MatrixData
variable {i l : ℕ}

def value (hk : k ≤ endIndex) (X : TangentV) (Y : Rows Ω A)
    (l : ℕ) (z : ℕ → Ω) :=
  Shot.factor A (r₀) w.2.1.2.1 X • (b.pack hk Y).response l z

theorem value_mem (hk : k ≤ endIndex) (X : TangentV) (Y : Rows Ω A) (hl : l ≤ s.grid.k) :
    MemLp (b.value hk X Y l) 128 ((ν₀).restrict ((h₀).safe l)) := by
  have hh := (b.pack hk Y).moment (by decide : (128:ℕ) ≠ 0) hl
  rw [show ((128:ℕ):ℝ≥0∞) = 128 by norm_num] at hh
  change MemLp (Shot.factor A (r₀) w.2.1.2.1 X • (b.pack hk Y).response l) 128 _
  exact hh.const_smul (Shot.factor A (r₀) w.2.1.2.1 X)

def nextRow (hk : k < endIndex) (X : TangentV) (Y : Rows Ω A) : Shot.Row Ω A :=
  let p := s.scheduled b.fit b.small hk.le
  (p.row_exists (h₀) b.room (b.value_mem hk.le X Y p.bound) b.measured (b.safe k hk)
    (r₀) (r k) (C*Real.log N) X).choose

def walk (X : TangentV) : ℕ → Rows Ω A
  | 0 => 0
  | k+1 =>
      let Y := walk X k
      if hk : k < endIndex then Function.update Y k (b.nextRow hk X Y) else Y

theorem kept {i k : ℕ} (X : TangentV) (hi : i < k) :
    b.walk X k i = b.walk X (i+1) i := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : i = k
    · rw [he]
    rw [walk]
    split
    · rw [Function.update_of_ne he,ih (by omega)]
    exact ih (by omega)

def motion (hk : k ≤ endIndex) (X : TangentV) := b.pack hk (b.walk X k)

def U (hk : k ≤ endIndex) (X : TangentV) := b.value hk X (b.walk X k)

theorem U_eq (hk : k ≤ endIndex) (X : TangentV) (hx : X.1 = 1)
    (hu : ‖direction (reverseVelocity (r₀) w.2.1.2.1 X)‖ ≤ Real.exp (8*A)) :
    b.U hk X = (b.motion hk X).response := by
  funext l z
  change Shot.factor A (r₀) w.2.1.2.1 X • _ = _
  rw [Shot.factor_one hx hu,one_smul]
  rfl

theorem U_mem (hk : k ≤ endIndex) (X : TangentV) (hl : l ≤ s.grid.k) :
    MemLp (b.U hk X l) 128 ((ν₀).restrict ((h₀).safe l)) :=
  b.value_mem _ _ _ hl

def reading (hi : i < endIndex) (X : TangentV) :=
  (s.scheduled b.fit b.small hi.le).cellReading (h₀) (r₀) (r i) (C*Real.log N) X
    (b.U hi.le X (level s N θ i))

theorem row_formula (hk : k ≤ endIndex) (X : TangentV) (hi : i < k) :
    ∀ᵐ z ∂ν₀, ∀ u, (b.walk X k i).read u z = b.good.indicator
      (fun t => Shot.trim A (b.reading (hi.trans_le hk) X u t /
        Shot.factor A (r₀) w.2.1.2.1 X)) z := by
  rw [b.kept X hi,walk]
  simp only [dif_pos (hi.trans_le hk),Function.update_self]
  let p := s.scheduled b.fit b.small (hi.trans_le hk).le
  exact (p.row_exists (h₀) b.room (b.U_mem (hi.trans_le hk).le X p.bound)
    b.measured (b.safe i (hi.trans_le hk)) (r₀) (r i) (C*Real.log N) X).choose_spec

end Board
end Gauge
end Critical.Shield.Method.Vary
