import Critical.AnnulusHeatCondition
import Critical.TangentWindTests

/-! T:Z on the complete raw Gaussian channels, read in the physical potential. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularHeatBillFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "TangentV" => Tangent.Match.Velocity MatrixData
variable {i l : ℕ}

open scoped ENNReal

def charge (hk : k ≤ endIndex) (X : TangentV) : ℝ :=
  ((s.scheduled b.fit b.small hk).blockNorm (h₀) (r₀) X
    (b.U hk X (level s N θ k))).toReal

theorem charge_nn (hk : k ≤ endIndex) (X : TangentV) : 0 ≤ b.charge hk X :=
  ENNReal.toReal_nonneg

theorem charge_finite (hk : k ≤ endIndex) (X : TangentV) :
    (s.scheduled b.fit b.small hk).blockNorm (h₀) (r₀) X
      (b.U hk X (level s N θ k)) ≠ ⊤ := by
  let p := s.scheduled b.fit b.small hk
  let Y := b.U hk X (level s N θ k)
  have hu : MemLp Y ((128:ℕ):ℝ≥0∞) ((ν₀).restrict ((h₀).safe (level s N θ k))) := by
    rw [show ((128:ℕ):ℝ≥0∞) = 128 by norm_num]
    exact b.U_mem hk X p.bound
  have hh := p.blockRow_mem (h₀) (a:=(r₀)) (X:=X) b.room (by decide : (128:ℕ) ≠ 0) hu
  rw [show ((128:ℕ):ℝ≥0∞) = 128 by norm_num] at hh
  exact p.blockNorm_finite (h₀) hh

theorem charge_first :
    b.charge (Nat.zero_le (endIndex)) =
      (s.scheduled b.fit b.small (Nat.zero_le _)).firstNorm (h₀) (r₀) := by
  funext X
  rw [charge,b.U_first]
  rfl

theorem charge_last (X : TangentV) :
    b.charge (le_refl (endIndex)) X =
      ((s.endShot b.fit b.small).blockNorm (h₀) (r₀) X (b.finalBlock.U X)).toReal := by
  let H := b.U (le_refl (endIndex)) X
  have hi {x y : ℝ} (p : s.Shot x) (q : s.Shot y) (he : x = y) :
      p.blockNorm (h₀) (r₀) X (H (s.grid.firstFace x)) =
        q.blockNorm (h₀) (r₀) X (H (s.grid.firstFace y)) := by subst y; rfl
  exact congrArg ENNReal.toReal
    (hi (s.scheduled b.fit b.small (le_refl (endIndex))) (s.endShot b.fit b.small)
      (by rw [Tangent.Radii.radius,if_neg (lt_irrefl _),Real.log_exp]
          unfold Critical.Budget.a; ring))

theorem charge_min (hk : k ≤ endIndex) :
    b.charge (min_le_right k (endIndex)) = b.charge hk := by
  have he {i j : ℕ} (hi : i ≤ endIndex) (hj : j ≤ endIndex) (he : i = j) :
      b.charge hi = b.charge hj := by subst j; rfl
  exact he _ _ (min_eq_left hk)

def bills (U F : ℕ → TangentV → ℝ) : Gauge.Bounds where
  D i := b.charge (min_le_right i (endIndex))
  U := U
  F := F

theorem prices (U F : ℕ → TangentV → ℝ) :
    b.finalBlock.close (endIndex)
      (s.openBlock b.fit b.small b.room (s.windBlock b.fit b.small b.room (b.bills U F))) =
    s.windBlock b.fit b.small b.room (b.bills U F) := by
  have ho : s.openBlock b.fit b.small b.room (s.windBlock b.fit b.small b.room (b.bills U F)) =
      s.windBlock b.fit b.small b.room (b.bills U F) := by
    unfold openBlock windBlock bills
    congr 1
    funext j
    by_cases hj : j = 0
    · subst j
      rw [if_pos rfl]
      exact b.charge_first.symm.trans (b.charge_min (Nat.zero_le _)).symm
    exact if_neg hj
  rw [ho]
  unfold EndBlock.close windBlock bills
  congr 1
  funext j X
  by_cases hj : j = endIndex
  · subst j
    rw [if_pos rfl]
    dsimp only
    rw [b.charge_min (le_refl _),b.charge_last,max_self]
  exact if_neg hj

end Board
end Gauge
end Critical.Shield.Method.Vary
