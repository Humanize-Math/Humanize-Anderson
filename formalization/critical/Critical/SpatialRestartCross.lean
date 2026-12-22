import Critical.SpatialRestartMean

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartCrossFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 80000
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




local instance spatialRestartCrossSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartCrossBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

def oldPulse (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (z : ℕ → Ω) (p : PT) :=
  let a := d.site hk
  let b := d.site (hi.trans hk)
  let input (x : UnitTorus) := Shot.returned a b z (Reading.pulse a x)
  ((a.S^3 / a.base^2:ℝ):ℂ) * (((b.base^2:ℝ):ℂ) *
    ⟪input p.1,d.current (hi.trans hk) (hi.trans hk) X z (input p.2)⟫_ℂ)

def oldDifference (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (z : ℕ → Ω) (p : PT) :=
  Reading.jump (d.site hk) z (d.force hk (hi.trans hk) X z -
    d.force (hi.trans hk) (hi.trans hk) X z) p

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem site_anchor (hk : k ≤ endIndex) :
    (d.site hk).a = (d.site (Nat.zero_le _)).a := by
  induction k with
  | zero => rfl
  | succ k ih => exact (d.site_pair hk).trans (ih (Nat.le_of_succ_le hk))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem same_principal (hi : i ≤ endIndex) (hk : k ≤ endIndex) :
    (d.site hk).b.ref.D = (d.site hi).b.ref.D := by
  have hh := (d.site_anchor hk).trans (d.site_anchor hi).symm
  exact (d.site hk).principal.trans ((congrArg RealAxis.HeatSymbol.D hh).trans
    (d.site hi).principal.symm)


omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem old_core (a b : Contact (ℕ → Ω) β) (z : ℕ → Ω)
    (hp : a.b.ref.D = b.b.ref.D) (v : State) (V U P T : Op) (p : PT)
    (hP : P = Shot.sandwich a z v V) (hT : T = Shot.sandwich b z v U) :
    Reading.report a.positive P p =
      ((a.S^3 / a.base^2:ℝ):ℂ) * (((b.base^2:ℝ):ℂ) *
        ⟪Shot.returned a b z (Reading.pulse a p.1),
          T (Shot.returned a b z (Reading.pulse a p.2))⟫_ℂ) -
        Reading.jump a z (V-U) p := by
  rw [hP,hT,Reading.report_pulse,Reading.jump,←mul_sub,
    ← Shot.restart a b z hp v V U,←mul_assoc,
    ←Complex.ofReal_mul,div_mul_cancel₀ _ (sq_pos_of_pos a.base_pos).ne']

/-- Restart of the old part of a motion at an arbitrary earlier
boundary, with its kinetic contribution included. -/
theorem old_report (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (z : ℕ → Ω) (p : PT) :
    Reading.report (d.site hk).positive (d.current hk (hi.trans hk) X z) p =
      d.oldPulse hk hi X z p - d.oldDifference hk hi X z p := by
  let a := d.site hk
  let b := d.site (hi.trans hk)
  let v := ((forward (r₀) w.2.1.2.1) X).2.1
  let V := d.force hk (hi.trans hk) X z
  let U := d.force (hi.trans hk) (hi.trans hk) X z
  exact old_core a b z (d.same_principal (hi.trans hk) hk) v V U
    (d.current hk (hi.trans hk) X z) (d.current (hi.trans hk) (hi.trans hk) X z) p
    (d.current_eq hk (hi.trans hk) X z) (d.current_eq (hi.trans hk) (hi.trans hk) X z)

def oldIntegral (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV)
    (x : UnitTorus) (z : ℕ → Ω) : ℝ :=
  (rad k ^ 8)⁻¹ * ∫ p in Shot.cube (rad k) (M*Real.log N) x,
    (d.oldPulse hk hi X z p - d.oldDifference hk hi X z p).re

theorem earlier_formula (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV)
    (x : UnitTorus) (z : ℕ → Ω) :
    d.earlierSlice hk hi X x z =
      (d.oldIntegral hk hi X x z - d.cubeProbe hk x (d.oldMean hk X)) / scaling w A (r₀) X := by
  change d.cubeProbe hk x (d.current hk (hi.trans hk) X z - d.oldMean hk X) / _ = _
  rw [map_sub]
  suffices hh : d.cubeProbe hk x (d.current hk (hi.trans hk) X z) = d.oldIntegral hk hi X x z by
    rw [hh]
  unfold oldIntegral
  change (rad k ^ 8)⁻¹ * (∫ p in Shot.cube (rad k) (M*Real.log N) x,
    (Reading.report (d.site hk).positive (d.current hk (hi.trans hk) X z) p).re) = _
  simp_rw [d.old_report hk hi X z]

end Board
end Gauge
end Critical.Shield.Method.Vary
