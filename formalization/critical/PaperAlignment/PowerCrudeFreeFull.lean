import PaperAlignment.PowerCrudeFreeRate
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreeFullFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ

open scoped ENNReal
open FreeSum
local notation "load₀" => d.physicalReadings
variable {g : ℝ}

def freeSample (hj : j < endIndex) (X : TangentV) (x : PT) (z : ℕ → Ω) :=
  Reading.report (d.site (j:=j+1) hj).positive
    (Reading.carry (d.site (j:=j+1) hj) (d.site hj.le) (d.current hj.le hj X z)) x

/-- Center with respect to the entire noise law, including all clipped rows. -/
def freeCentered (hj : j < endIndex) (X : TangentV) (x : PT) (z : ℕ → Ω) :=
  d.freeSample hj X x z - ∫ b, d.freeSample hj X x b ∂ν₀

theorem free_center_bound (hj : j < endIndex) (X : TangentV) (x : PT)
    (hh : Bound ν₀ 128 (d.moved hj X x) H) :
    Bound ν₀ 128 (d.freeCentered hj X x) (H+H) := by
  let a := d.site (j:=j+1) hj
  let b := d.site (j:=j) hj.le
  let P₀ := Reading.projected (d.seedEntry hj.le X)
  let c := Reading.report a.positive (Reading.carry a b P₀) x
  let F := d.moved hj X x
  have he : d.freeSample hj X x = fun z => F z + c := by
    funext z
    change Reading.report a.positive (Reading.carry a b (d.current hj.le hj X z)) x =
      Reading.report a.positive (Reading.carry a b (d.current hj.le hj X z - P₀)) x +
        Reading.report a.positive (Reading.carry a b P₀) x
    rw [Reading.carry_sub,Reading.report_sub,sub_add_cancel]
  have hc : d.freeCentered hj X x = fun z => F z - ∫ b, F b ∂ν₀ := by
    funext z
    rw [freeCentered,he,integral_add (hh.integral (by decide)) (integrable_const c)]
    simp [F]
  rw [hc]
  exact hh.sub (Bound.constant (hh.mean (by decide))) (by decide)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem cover_both {L H : ℝ} {S : Set (ℕ → Ω)}
    {F : (ℕ → Ω) → ℂ} (hS : MeasurableSet S) (h : Bound ((ν₀).restrict S) 128 F L)
    (he : Bound ((ν₀).restrict Sᶜ) 128 F H) : Bound ν₀ 128 F (L+H) := by
  have hh := (h.indicator hS).add (he.indicator hS.compl) (by decide)
  have heq : F = fun z => S.indicator F z + Sᶜ.indicator F z := by
    funext z
    by_cases hz : z ∈ S <;> simp [hz]
  rw [heq]
  exact hh

theorem moved_full (hj : j < endIndex) (X : TangentV) (x : PT)
    (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (hm : d.Retention) (hh : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 96 ≤ A) (hB : 8*((2+1)+B+1)+2 ≤ A)
    (he : d.good = (h₀).safe (level s N θ (endIndex)))
    (hra : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hl : 0 ≤ L) (hc : eLpNorm (d.moved hj X x) 128 (d.pointLaw (j+1)) ≤ ENNReal.ofReal L) :
    Bound ν₀ 128 (d.moved hj X x) (L + Real.exp (-2*A)*H) := by
  have hi := d.moved_high hj X x hp hm hh hf hn hB
  have hg : d.good ⊆ (h₀).safe (level s N θ (j+1)) := by
    rcases (show j+1 ≤ endIndex from hj).eq_or_lt with h'|h'
    · rw [h',he]
    exact d.safe _ h'
  have hu : Bound (d.pointLaw (j+1)) 128 (d.moved hj X x) L :=
    ⟨hl,hi.measured.mono_measure Measure.restrict_le_self,by simpa using hc⟩
  refine cover_both d.measured (hu.mono_measure (Measure.restrict_mono hg le_rfl)) ?_
  refine (hi.short _ hra).mono (le_of_eq ?_)
  rw [mul_right_comm,←Real.exp_add]
  ring_nf

end Board
end Gauge
end Critical.Shield.Method.Vary
end
