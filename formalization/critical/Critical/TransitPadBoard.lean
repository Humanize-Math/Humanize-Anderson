import Critical.TransitPadClock
import Critical.TransitPadRate
import Critical.AnnulusHeatFirst

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPadBoardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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



variable {b : ℝ} {a : Plan b} {r : Method a.setup} {t : Gauge W φ r B A}
  {k : ℕ}
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem level_end : level s N θ (endIndex) = last := by
  unfold level
  rw [Tangent.Radii.radius,if_neg (lt_irrefl _),Real.log_exp]
  congr 1
  unfold Critical.Budget.a
  ring

theorem off_end (hr : Regime C N θ) (hk : k ≤ endIndex) (X : TangentV) :
    (d.motion hk X).off ((last)+1) := by
  apply (d.motion_off hk X _).mpr
  intro i hi
  exact Nat.lt_succ_of_le ((d.level_le (le_refl _) (hi.le.trans hk) hr).trans_eq (level_end (s:=s) (N:=N) (θ:=θ)))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem tape_match (h : t.Room w) (he : s.PadPrefix t) (p : t.Shot y)
    (hy : -Critical.Budget.a*A ≤ y) :
    (h₀).channels (last) = Pad.short
      (Nat.succ_le_succ (he.face (s.endShot d.fit d.small) p hy))
      (h.channels (t.grid.firstFace y)) := by
  funext i
  simp only [Room.channels,Pad.short,Pad.index,Fin.coe_castLE]
  split
  · rfl
  simp only [he.same,he.aligned (s.endShot d.fit d.small) (Nat.le_of_lt_succ i.isLt)]

/-- Use exactly the displacement chosen by the board, with subsequent responses
computed on the chosen extension of its physical grid. -/
def follow (h : t.Room w) (hk : k ≤ endIndex) (X : TangentV) :=
  h.jointResponse (coord ((last)+1)) (d.motion hk X).perturb
    ((d.motion hk X).offset : Measure UnitTorus)

theorem follow_self (hk : k ≤ endIndex) (X : TangentV) (hx : X.1 = 1)
    (hu : ‖direction (reverseVelocity (r₀) w.2.1.2.1 X)‖ ≤ Real.exp (8*A)) :
    d.follow (h₀) hk X = d.U hk X := (d.U_eq hk X hx hu).symm

theorem shift (h : t.Room w) (he : s.PadPrefix t) (p : t.Shot y)
    (hy : -Critical.Budget.a*A ≤ y) (hr : Regime C N θ)
    (hk : k ≤ endIndex) (X : TangentV) :
    ∃ (Γ I : Type) (_ : MeasurableSpace Γ) (u : h.RawMotion (t.grid.firstFace y) Γ I),
      (∀ j, u.off j ↔ ∀ i < k, level s N θ i < j) ∧
        ∀ j, u.response j =ᵐ[ν₀] d.follow h hk X j := by
  obtain ⟨u,hu,hv⟩ := (d.motion hk X).extend h (he.face (s.endShot d.fit d.small) p hy)
    (by linarith only [s.large]) (d.tape_match h he p hy) (d.off_end hr hk X)
  exact ⟨_,_,_,u,fun j => (hu j).trans (d.motion_off hk X j),hv⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
