import Critical.TransitArcGreenInputs
import Critical.TransitArcGreenMoments
import Critical.AnnulusFrozenReceipt
import Critical.TangentThermalSeedRange
import Critical.SpatialRestartLadder
import Critical.TangentDuoCalibrated
import Critical.TangentDuoFlat
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenSlotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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

open Even.Pieces
variable {lo D e : ℕ} {a₁ : ℝ} {S : Set (ℕ → Ω)}
local notation "active₀" => Room.frozenSafe (h₀) (level s N θ (j+1))
local notation "ν₁" => Measure.restrict (ν₀) (active₀)


local notation "ind" => level s N θ
variable {r : ℕ}

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem sensor_radius_small (hj : j ≤ endIndex) :
    sensorRadius s (ind j) ≤ rad j / A^13 := by
  have ha := s.pos
  have ha' := d.fit.positive.le.trans d.fit.low
  have hr := d.fit.pos hj
  have hu : Real.sqrt (s.grid.t (ind j+1)) ≤ A^7*rad j := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,(d.level_bound hj).trans ?_⟩
    rw [mul_pow,←pow_mul]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ ha' (by decide)) (sq_nonneg _)
  unfold sensorRadius
  refine (div_le_div_of_nonneg_right hu (by positivity)).trans_eq ?_
  field_simp
  ring

def GreenChecks (hj : j < endIndex) (X : TangentV) (r D o : ℕ) (H L : ℝ)
    (E : Set (ℕ → Ω)) : Prop :=
  forward (r₀) w.2.1.2.1 X ≠ 0 →
  let l := ind j
  A^o*s.grid.t 0 < s.grid.t (l+1) →
  let a₁ := A^(r+13)*H/scaling w A (r₀) X
  d.Restarts j l (j-r) D 15 a₁ (Real.exp (L*A)) X ∧
  ∀ p : PT,
    d.greenTicket hj X l (j-r) D a₁ L E
      (fun z => Reading.report (d.site hj.le).positive (d.current (k:=j+1) hj.le hj X z) p) ∧
    d.greenTicket hj X l (j-r) D a₁ L E (d.sampleEntry (j:=j+1) hj X p)

theorem green_slot (hj : j < endIndex) (hw : w ∈ Plate β J A) (hr : Regime C N θ)
    (ht : d.Retention) (hs : d.SafeCost) (hcal : d.Certified)
    (hn : ((j+1:ℕ):ℝ) ≤ A) (hm : |M| ≤ A)
    (hL : 10 ≤ L) (hp : Price A D 15 ∧ Margin A θ D 1)
    (hex : ∀ {H c : ℝ}, 0 ≤ H →
      (A^(36+1))⁻¹*H + (Real.exp (c*A)*H)*Real.exp (-((c+1)*A)) ≤ (A^36)⁻¹*H)
    (hX : d.FlatScale X H)
    (hrep : d.FrozenSurvey (j+1) f n u γ c E) (hc : historyExponent m+44 ≤ c)
    (hb : d.GreenChecks hj X r D o H L E)
    (hY : scaling w A (r₀) X ≤ Real.exp (13*A)*H →
      d.Higher X 256 H (historyExponent m+52))
    (hx : forward (r₀) w.2.1.2.1 X ≠ 0)
    (hlate : A^(28+o)*s.startTime < (rad j)^2) :
    ∃ ρ ≤ rad j/A^13, d.LocalRows hj X ρ H (L+14) (overhead θ D + (r+13)) := by
  have ha := d.fit.positive.le.trans d.fit.low
  have hσ := (balancing_norm s.pos.le hx).trans hX.velocity
  have hl := d.level_inside hr hj
  have he : A^o*s.grid.t 0 < s.grid.t (ind j+1) := by
    rw [s.grid.start]
    exact ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (Nat.le_add_left o 28))
      s.startTime_pos.le).trans_lt hlate).trans_le
        (d.level_square hj.le le_rfl (d.restart_level_open hj.le))
  obtain ⟨hb',hy⟩ := hb hx he
  have h := d.retained_register (r:=r) ht hs hj hl hw hn (fun i _ => hcal i) hm hL
    hX.nonneg hX.velocity hσ hp.1
    (fun i _ hi => (hX.readings i (hi.trans hj.le)).trans
      (le_mul_of_one_le_left hX.nonneg (one_le_pow₀ ha)))
  have ha₁ : (σ₀)*(A^(r+13)*H/(σ₀)) ≤ A^(r+13)*H := by
    have hh : 0 < (σ₀) := Shot.factor_pos _ _ _ _
    field_simp
  exact ⟨_,d.sensor_radius_small hj.le,d.green_local_rows h hb' hp.2 hX.nonneg hσ ha₁ hr
    ht (hY hσ) hX.velocity hrep hc (hex hX.nonneg) hy⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
