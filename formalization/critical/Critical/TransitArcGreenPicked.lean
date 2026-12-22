import Critical.TransitArcGreenLoose
import Critical.SpatialRestartPrior
import Critical.TangentDuoOld
import Critical.TangentDuoCalibrated
import Critical.AnnulusEvenSum
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenPickedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance arcGreenPickedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcGreenPickedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "crude" => Real.exp ((historyExponent m+21)*A)
local notation "small" => Real.exp (-42*A)
local notation "ε₀" => Real.exp (-16*A)
variable {G : ℝ} {r : ℕ} {χ : ℝ}

variable {e : ℕ}

def SourceRows (j e : ℕ) : Prop :=
  ∀ k, j-depth θ ≤ k → k ≤ j → ∀ hk : k < endIndex,
    d.NoiseAgrees k ∧ d.RowSource hk.le e

theorem green_restarts (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M θ : ℝ) (hh : 103 < m.H) :
    ∀ᶠ N in atTop, ∀ {A C J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {j l e D r : ℕ} {u : ℝ} {X : TangentV} {H : ℝ},
      j < Tangent.Radii.count N A θ → w ∈ Plate β J A → ‖w.2.1.2.1‖ ≤ 1 →
      Regime C N θ → d.SafeCost → d.FlatScale X H →
      forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X ≠ 0 →
      d.SourceRows j e → r+4 ≤ D → 12+e ≤ D → historyExponent m+61 ≤ u →
      let a₁ := A^(r+13)*H/scaling w A (Tangent.Radii.radius N A θ 0) X
      d.OldWindows j l (j-r) u a₁ X →
      d.Restarts j l (j-r) D 15 a₁ (Real.exp ((u-15)*A)) X := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 <|
    (green_response W φ m B M).and ((channels_ready W φ m B).and ((row_upper β M).and
      ((annularGain_large 128).and (cube_price M))))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (2*φ.radius),
    eventually_ge_atTop m.d.φ.radius, retention W φ m B hh, count_length θ]
    with N hn hφ hm hret hlen
  intro A C J s w d j l e D r u X H hj hw hw' hr hsc hX hx ha hD hD' hu a₁ hh
  obtain ⟨hs,hc,hp,hg,hc'⟩ := h₀' A (hn.trans d.fit.low)
  have hc := hc d hw.1
  have he := d.fit.positive.le.trans d.fit.low
  have hA : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hw.1
  have ht := d.old_selected_history hh (hret d hA hw') hsc hX.nonneg hX.velocity
    ((balancing_norm s.pos.le hx).trans hX.velocity)
    (fun i _ hi => (hX.readings i (hi.trans hj.le)).trans
      (le_mul_of_one_le_left hX.nonneg (one_le_pow₀ he))) hu (hp d.fit) (hc' d.fit).2.1
  intro k hk hk' hk₀ x
  have hl : (k:ℝ) ≤ A := (Nat.cast_le.mpr hk₀.le).trans (hlen d.fit)
  have hguard := d.wide_guard hk₀.le hr hw hl (hφ.trans d.fit.low) (hm.trans d.fit.low)
    hD (by omega : k ≤ (j-r)+r)
  obtain ⟨hnoise,hrow⟩ := ha k hk hk' hk₀
  obtain ⟨E,hE,hf,hb⟩ := hs d hk₀.le hc hnoise hrow
  exact d.green_selected hk₀ x (d.shortLine_crude hk₀.le (hp d.fit) hc x) hg hE hf
    (hb hguard hD' X x) (ht k hk hk' hk₀ x)

end Board
end Gauge
end Critical.Shield.Method.Vary
