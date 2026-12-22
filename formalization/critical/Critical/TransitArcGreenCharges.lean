import Critical.TransitArcGreenPick
import Critical.TransitArcGreenSlot
import Critical.TransitArcGreenStore
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenChargesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance arcGreenChargesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcGreenChargesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
local notation "ℓ₀" => M*Real.log N
local notation "T₀" => (2*(|M*Real.log N|+1))^4



open Shot
local notation "ind" => level s N θ


variable {e r : ℕ}


local notation "ε₀" => Real.exp (-16*A)
local notation "u₀" => (historyExponent m+61)
local notation "hop" => (4*(r+2)+3)


theorem green_points (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M θ : ℝ) :
    ∀ᶠ N in atTop, ∀ {A C J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {j l e r : ℕ} {a₁ L : ℝ} {E : Set (ℕ → Ω)}
      {X : TangentV} (hj : j < Tangent.Radii.count N A θ),
      w ∈ Plate β J A → Regime C N θ → e+1 ≤ 4*(r+2)+3 →
      (d.NoiseAgrees j ∧ d.RowSource hj.le e) →
      (d.NoiseAgrees (j+1) ∧ d.RowSource (k:=j+1) hj e) →
      ∀ p : PT,
      d.OldMajor (j:=j) (k:=j+1) hj.le hj X (j-r) p
        (sensorRadius s l) a₁ (Real.exp (L*A)) E →
      d.OldMajor (j:=j+1) (k:=j+1) hj hj X (j-r) p
        (sensorRadius s l) a₁ (Real.exp (L*A)) E →
      d.greenTicket hj X l (j-r) (4*(r+2)+3) a₁ L E
        (fun z => Reading.report (d.site hj.le).positive (d.current (k:=j+1) hj.le hj X z) p) ∧
      d.greenTicket hj X l (j-r) (4*(r+2)+3) a₁ L E (d.sampleEntry (j:=j+1) hj X p) := by
  obtain ⟨L,γ,hL,hγ,hp⟩ := Room.warm_legs q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 <|
    (point_pulse_price m L hγ).and ((channels_ready W φ m B).and (annularGain_large 128))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (2*φ.radius),
    eventually_ge_atTop m.d.φ.radius,eventually_ge_atTop m.dependency,
    eventually_ge_atTop (800:ℝ),count_length θ] with N hn hφ hm hdep hn' hlen
  intro A C J s w d j l e r a₁ c E X hj hw hr he ha hb p hu hv
  obtain ⟨hd,hc,hg⟩ := h₀' A (hn.trans d.fit.low)
  have hc := hc d hw.1
  have hn : ((j+1:ℕ):ℝ) ≤ A := (Nat.cast_le.mpr hj).trans (hlen d.fit)
  have ht {i : ℕ} (hi : i ≤ j+1) (h : d.NoiseAgrees i ∧ d.RowSource (hi.trans hj) e)
      (hu : d.OldMajor (k:=j+1) (hi.trans hj) hj X (j-r) p
        (sensorRadius s l) a₁ (Real.exp (c*A)) E) :
      d.greenTicket hj X l (j-r) (4*(r+2)+3) a₁ c E
        (fun z => Reading.report (d.site (hi.trans hj)).positive
          (d.current (k:=j+1) (hi.trans hj) hj X z) p) := by
    let t := s.scheduled d.fit d.small (hi.trans hj)
    have hsl := d.green_slender hn' (hi.trans hj)
    change Alarm.Thermal.Slender (- -Real.log (Tangent.Radii.radius N A θ i)) at hsl
    rw [neg_neg] at hsl
    have hleg := hp d.room.self_of_nhds t.bound t.arc hsl
    exact d.point_major (hi.trans hj) hj hg p hu (d.point_alternatives (hi.trans hj) hj hi
      hr hw hn (hφ.trans d.fit.low) (hm.trans d.fit.low) (hdep.trans d.fit.low)
      (by linarith only [s.large]) hγ hL hleg hd hc h.1 he (by omega) h.2 X p)
  rw [funext (d.sample_eq hj X p)]
  exact ⟨ht (Nat.le_succ j) ha hu,ht le_rfl hb hv⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
