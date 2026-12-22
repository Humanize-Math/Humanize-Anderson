import Critical.TransitArcGreenShelterMeasure
import Critical.AnnulusFreeRareCoupled
import Critical.AnnulusFreePointInside
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularRareCrossFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000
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



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Even.Pieces Shot.Thermal
local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)

omit [Nonempty Ω] in
theorem shelter_cross (hj : j < endIndex) (t : UnitTorus) (u : Local.Lattice.Site (Tangent.Radii.order N A θ j))
    {ρ : ℝ} {D : ℕ} {S : Set (ℕ → Ω)} (hS : MeasurableSet S) {ν : Measure (ℕ → Ω)}
    (hp : ∀ T, MeasurableSet T → ν.real T ≤ (ν₀).real (T ∩ S) ∨
      ν.real T ≤ (d.savedLaw hj t u).real (S ×ˢ T))
    (h : SensorBound (W:=W) (A:=A) ρ D c ((ν₀).restrict S)) :
    SensorBound (W:=W) (A:=A) ρ D c ν := by
  intro y T hT
  have ht := (rawInfo W _).le _ hT
  have hu (B : Set (ℕ → Ω)) (hB : MeasurableSet[(rawInfo W (Metric.closedBall y ρ)).space] B) :
      (ν₀).real (S ∩ B) ≤ Real.exp (-greenRate D A*A)*(ν₀).real B + Real.exp (-(256*(c+2))*A) := by
    have hh := h y B hB
    rwa [Measure.real,Measure.restrict_apply ((rawInfo W _).le _ hB),inter_comm] at hh
  rcases hp T ht with he|he
  · rw [inter_comm] at he
    exact he.trans (hu T hT)
  let g := d.pairs (k:=j+1) hj
  let i := d.savedTag hj u
  have hmatch := Window.matches W ((h₀).channels (endLevel))
    (tube_open (endLevel) (g.level i) (g.center i t) (g.width i))
  exact he.trans (hmatch.transfer hS (Real.exp_pos _).le (Real.exp_pos _).le hu hT)

theorem coupled_reports {i D : ℕ} (hj : j < endIndex) (t : UnitTorus)
    (u : Local.Lattice.Site (Tangent.Radii.order N A θ j)) (p : PT)
    (hl : pdepth θ 32 < j) (hi : i < j-1) (hlo : j-(pdepth θ 32+1) ≤ i)
    (hr : rad (j-1) ≤ A^17*rad i) (hf : d.ShelterMeasures hj X H D c)
    (hn : 1 ≤ N) (hh : 0 ≤ H) :
    let S := (h₀).safe (ind j)
    let Q := d.shelter i j (t+Local.Lattice.center u)
    let F := d.reportDelta hj.le hj.le X p
    2*(ν₀).real (S \ Q) ≤ Real.exp (-A/80) →
    Capped ((d.savedLaw hj t u).restrict (Q ×ˢ Q)) 128 F (N^(-80:ℝ)*H) →
    Capped ((d.savedLaw hj t u).restrict (S ×ˢ S)) 128 F
      (N^(-80:ℝ)*H + 2*(2*(N^(-1/5:ℝ)*H))) := by
  intro S Q F hbad hq
  have hs := d.room.self_of_nhds.safe_meas (s.scheduled d.fit d.small hj.le).bound
  have hq' := d.shelter_meas i hj.le (t+Local.Lattice.center u)
  have he : N^(-80:ℝ)*H + 4*(N^(-15:ℝ)*H) ≤ N^(-80:ℝ)*H + 2*(2*(N^(-1/5:ℝ)*H)) := by
    linarith only [mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn
      (by norm_num : (-15:ℝ) ≤ -1/5)) hh]
  refine Capped.mono (coupled_alarm (F:=fun z => Reading.report (d.site hj.le).positive
    (d.current hj.le hj.le X z) p) (d.localRead_le hj t u) hs hq' hbad hq ?_) he
  intro ν hν hτ hp
  exact hf hl i hi hlo hr _ ν hν hτ (d.shelter_cross hj t u (hs.diff hq') hp) p

end Board
end Gauge
end Critical.Shield.Method.Vary
