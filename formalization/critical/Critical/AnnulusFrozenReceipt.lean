import Critical.AnnulusFrozenIdle

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenReceiptFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- Only the explicitly local estimates are required. The norms of old
observations and all offset averages are inferred from the same experiment. -/
def Callback (hj : j < endIndex) (X : TangentV) (r D f n : ℕ) (u H : ℝ)
    (E : Set (ℕ → Ω)) :=
  forward (r₀) w.2.1.2.1 X ≠ 0 →
    ∀ l ∈ between s N θ j, A^(f+2+2*(4*n))*s.grid.t 0 < s.grid.t (l+1) →
    let a₁ := A^(r+13)*H/scaling w A (r₀) X
    d.Restarts j l (j-r) D 15 a₁ (Real.exp ((u-14)*A)) X ∧
    d.LocalPrices hj X l f n (j-r) D a₁ (u-14) E

variable {r D : ℕ}

theorem callback_relay (hr : d.Retention) (hs : d.SafeCost) (hj : j < endIndex)
    (hw : w ∈ Plate β J A) (hn : ((j+1:ℕ):ℝ) ≤ A)
    (hc : ∀ i < j+1, ∀ hi : i ≤ endIndex, d.Calibrated hi)
    (hm : |M| ≤ A) (hu : 24 ≤ u)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hp : Price A D 15 ∧ Margin A θ D (entryOrder))
    (hd : ∀ i, j-r ≤ i → i ≤ j → (load₀).D i X ≤ A^r * H)
    (he : MeasurableSet E) (ht : RateProbes s K)
    (hb : d.Callback hj X r D f n u H E) (hx : forward (r₀) w.2.1.2.1 X ≠ 0) :
    d.FrozenRelay hj X (overhead θ D + (r+13)) f n u H E := by
  intro l hl hy
  have hh := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hv) (Real.exp_pos _)
  have hf := (balancing_norm s.pos.le hx).trans hv
  obtain ⟨hb',hc'⟩ := hb hx l hl hy
  have hu' : 10 ≤ u-14 := by linarith only [hu]
  have h := d.retained_register hr hs hj hl hw hn hc hm hu' hh hv hf hp.1 hd
  have ha : (σ₀)*(A^(r+13)*H/(σ₀)) ≤ A^(r+13)*H := by
    have hh : 0 < (σ₀) := Shot.factor_pos _ _ _ _
    field_simp
  have hz := d.frozen_rows_from_restart h hb' hp.2 hh hf ha he
    (Finset.mem_Ico.mp hl).2 ht hc'
  rwa [sub_add_cancel] at hz

end Board
end Gauge
end Critical.Shield.Method.Vary
