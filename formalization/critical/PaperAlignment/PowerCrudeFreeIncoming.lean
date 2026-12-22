import PaperAlignment.PowerCrudeFreeCanonical
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreeIncomingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
set_option maxRecDepth 3500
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


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

open Even.Pieces
local notation "ord" => Tangent.Radii.order N A θ j
local notation "C₁" => FreeSum.Cell (ord)
local notation "ell" => M*Real.log N

/-- Incoming physical heat-kernel evaluation at the current, unadvanced step. -/
def sourceEntry (hj : j < endIndex) (X : TangentV) (p : PT) (z : ℕ → Ω) :=
  Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z) p

/-- Separation and approximation are required at a single cutoff.
The local sigma field contains the taped input of the corresponding cell. -/
structure Incoming (hj : j < endIndex) (X : TangentV) (E : ℝ) : Prop where
  far : ∀ p : PT, (ell)*rad j < dist p.1 p.2 →
    Bound ν₀ 128 (d.sourceEntry hj X p) E
  approx : ∀ (t : UnitTorus) (i : C₁) (p : PT), dist p.1 (tile t i) ≤ 3/2*((ell)*rad j) →
    dist p.2 (tile t i) ≤ 3/2*((ell)*rad j) → dist p.1 p.2 ≤ (ell)*rad j →
    ∃ Y : (ℕ → Ω) → ℂ, Measurable[d.localRead hj t i] Y ∧
      Bound ν₀ 128 (fun z => d.sourceEntry hj X p z - Y z) E

theorem incoming_refresh {E : ℝ} (hj : j < endIndex) (h : d.Incoming hj X E)
    (t : UnitTorus) (i : C₁) (p : PT)
    (h₁ : dist p.1 (tile t i) ≤ 3/2*((ell)*rad j))
    (h₂ : dist p.2 (tile t i) ≤ 3/2*((ell)*rad j))
    {l : ℕ} (hl : l ≤ 128) :
    Capped (Twin.law ν₀ (d.localRead_le hj t i)) l
      (fun z => d.sourceEntry hj X p z.1 - d.sourceEntry hj X p z.2) (2*E) := by
  let F := d.sourceEntry hj X p
  have ha : ∃ Y : (ℕ → Ω) → ℂ, Measurable[d.localRead hj t i] Y ∧
      Bound ν₀ 128 (fun z => F z - Y z) E := by
    rcases lt_or_ge ((ell)*rad j) (dist p.1 p.2) with hf|hn
    · refine ⟨fun _ => 0,measurable_const,?_⟩
      simp only [sub_zero]
      exact h.far p hf
    exact h.approx t i p h₁ h₂ hn
  obtain ⟨Y,hY,hf⟩ := ha
  have hL := hf.lift _ (Twin.first ν₀ (d.localRead_le hj t i))
  have hR := hf.lift _ (Twin.second ν₀ (d.localRead_le hj t i))
  rw [two_mul]
  refine ⟨_,((hL.sub hR (by decide)).limit hl).norm,?_⟩
  filter_upwards [Twin.same ν₀ (d.localRead_le hj t i) hY] with z hz
  change ‖F z.1 - F z.2‖ ≤ ‖F z.1 - Y z.1 - (F z.2 - Y z.2)‖
  rw [hz,sub_sub_sub_cancel_right]

end Board
end Gauge
end Critical.Shield.Method.Vary
end
