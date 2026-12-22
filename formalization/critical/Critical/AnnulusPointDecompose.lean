import Critical.AnnulusPointPair

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointDecomposeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 70000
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


open Reading in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem site_restart (a b : Contact (ℕ → Ω) β) (z : ℕ → Ω)
    (he : a.b.ref.D = b.b.ref.D) (ha : a.a = b.a) (v : State)
    (V U P₁ P₀ T₁ T₀ : Op) (x : PT)
    (h₁ : T₁ = Shot.sandwich a z v V) (h₂ : T₀ = Shot.sandwich b z v U) :
    report a.positive T₁ x - report a.positive P₁ x =
      report a.positive (carry a b (T₀-P₀)) x + Reading.drift a b z T₀ x -
        jump a z (V-U) x - report a.positive (P₁ - carry a b P₀) x := by
  rw [h₁,h₂,entry_restart a b z he ha v V U x,carry_sub,report_sub,report_sub]
  abel

variable (hj : j < Tangent.Radii.count N A θ)

def moved (X : TangentV) (x : PT) (z : ℕ → Ω) : ℂ :=
  Reading.report (d.site (j:=j+1) hj).positive (Reading.carry (d.site (j:=j+1) hj) (d.site (j:=j) hj.le)
    ((d.current (j:=j) (k:=j+1) hj.le hj) X z - Reading.projected (d.seedEntry hj.le X))) x

def transferError (X : TangentV) (x : PT) (z : ℕ → Ω) :=
  Reading.drift (d.site (j:=j+1) hj) (d.site (j:=j) hj.le) z ((d.current (j:=j) (k:=j+1) hj.le hj) X z) x

def transferJump (X : TangentV) (x : PT) (z : ℕ → Ω) :=
  Reading.jump (d.site (j:=j+1) hj) z (d.force (j:=j+1) (k:=j+1) hj hj X z - d.force (j:=j) (k:=j+1) hj.le hj X z) x

def meanChange (X : TangentV) (x : PT) :=
  Reading.report (d.site (j:=j+1) hj).positive (Reading.projected (d.seedEntry (j:=j+1) hj X) -
    Reading.carry (d.site (j:=j+1) hj) (d.site (j:=j) hj.le) (Reading.projected (d.seedEntry hj.le X))) x

theorem sample_eq (X : TangentV) (x : PT) (z : ℕ → Ω) :
    d.sampleEntry (j:=j+1) hj X x z =
      Reading.report (d.site (j:=j+1) hj).positive
        (d.current (j:=j+1) (k:=j+1) hj hj X z) x := by
  unfold sampleEntry Shot.blockEntry Reading.report current site
  rfl

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem diagonal_eq (X : TangentV) (x : PT) :
    d.diagonal (j:=j+1) hj X x =
      Reading.report (d.site (j:=j+1) hj).positive
        (Reading.projected (d.seedEntry (j:=j+1) hj X)) x := by
  unfold diagonal Shot.centerValue site seedEntry
  rfl

set_option maxHeartbeats 24000
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem site_pair : (d.site (j:=j+1) hj).a = (d.site hj.le).a := by
  unfold site Room.contact
  rfl

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem site_ref : (d.site (j:=j+1) hj).b.ref.D = (d.site hj.le).b.ref.D :=
  (d.site (j:=j+1) hj).principal.trans ((congrArg RealAxis.HeatSymbol.D (d.site_pair hj)).trans
    (d.site hj.le).principal.symm)

/-- Decomposition on the same realization, including ties at the first face.
No regularity of the noise motions as random functions is needed. -/
theorem point_decomposition (X : TangentV) (x : PT) (z : ℕ → Ω) :
    d.residue (j:=j+1) hj X x z = d.moved hj X x z + d.transferError hj X x z -
      d.transferJump hj X x z - d.meanChange hj X x := by
  let v := ((forward (r₀) w.2.1.2.1) X).2.1
  let V := d.force (j:=j+1) (k:=j+1) hj hj X z
  let U := d.force (j:=j) (k:=j+1) hj.le hj X z
  have hs := site_restart (d.site (j:=j+1) hj) (d.site hj.le) z (d.site_ref hj) (d.site_pair hj) v V U
    (Reading.projected (d.seedEntry (j:=j+1) hj X))
    (Reading.projected (d.seedEntry hj.le X))
    (d.current (j:=j+1) (k:=j+1) hj hj X z)
    (d.current (j:=j) (k:=j+1) hj.le hj X z) x
    (d.current_eq (j:=j+1) (k:=j+1) hj hj X z)
    (d.current_eq (k:=j+1) hj.le hj X z)
  have hc := congrArg₂ (fun u v : ℂ => u-v) (d.sample_eq hj X x z) (d.diagonal_eq hj X x)
  have he := hc.trans hs
  simp only [moved,transferError,transferJump,meanChange,residue,Pi.sub_apply,V,U] at he ⊢
  with_reducible exact he

end Board
end Gauge
end Critical.Shield.Method.Vary
