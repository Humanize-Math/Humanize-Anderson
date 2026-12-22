import Critical.TangentSlotPulseLocal
import Critical.TangentSlotPulseRadii
import Critical.TangentSlotPulseMeasures
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPulseActiveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotPulseActiveSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPulseActiveBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^3*(rad k)


variable {γ t : ℝ} {D : ℕ}


variable {c' χ price : ℝ}


def pausePower (o : ℕ) := (4*(4*(o+2)+3)+15)+(o+13)+1

theorem pulse_specific (hs : d.DecisionSignals)
    (hsafe : d.SafeCost) (hcert : d.Certified) (hw : w ∈ Plate β J A) (hr : d.Retention)
    (h : Regime C N θ) (hj : j < endIndex)
    (hi : i < s.grid.k) (he : i < level s N θ j)
    (hk : k ≤ j) (hb : StopBand (s:=s) (N:=N) (θ:=θ) j o i k)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A)
    (hdep : m.dependency ≤ A) (ha : 12 ≤ A) (hM : |M| ≤ A) (hn : (j:ℝ) ≤ A)
    (hA : Price A (4*(o+2)+3) 16)
    (p : PT) (hγ : 0 < γ) (hL : 0 < L)
    (hp : ∀ z x, WarmLeg ((h₀).contact hi.le (s.grid.arc_right i)) z x A L γ)
    (hV : d.Scalable X H c)
    (hX : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hx : forward (r₀) w.2.1.2.1 X ≠ 0)
    (hd : ∀ a, k ≤ a → a < j → (load₀).D a X ≤ A^o*H)
    (hU : ∀ z, ‖(h₀).jointRate (π₀) i z‖ ≤ Real.exp (c'*A))
    (hE : d.PulsePrices price (offsetGain χ/8))
    (hv : d.FrozenHigh X 256 (σ₀) price) (hprice : 0 ≤ price)
    (hK : PulseCost q (pausePower o) A χ c c' γ L price) (hχ : 0 < χ)
    (E : Set (ℕ → Ω)) :
    let a := (h₀).contact hi.le (s.grid.arc_right i)
    let hπ := (pause_le s N θ (j+1) i).trans hj
    let V := d.changeResponse X (hk.trans hj.le) hπ i
    Capped ((ν₀).restrict (d.slotSafe (j+1) E)) 128 (pulseChange a 0 V p)
      (strip χ A * H/2/(s.grid.t (i+1))^3) := by
  intro a hπ V
  have hp₁ : k ≤ pause s N θ (j+1) i := by
    refine le_of_not_gt fun h' => ?_
    exact (not_le.mpr (d.pause_after hj h h'.le (Nat.lt_succ_of_le hk))) hb.2.2.1
  have hp₂ : pause s N θ (j+1) i ≤ j :=
    le_of_not_gt fun h' => (not_le.mpr he) (pause_before h')
  have hτ : s.grid.logPoint (i+1) ≤ -A/100 :=
    (s.grid.logPoint_mono he).trans
      ((s.scheduled d.fit d.small hj.le).arc.1.trans (d.radius_upper hj.le))
  have he' : d.slotSafe (j+1) E ⊆ (h₀).safe i := by
    rw [← hs.safe hi.le]
    exact fun _ hz => (h₀).frozen_later
      (he.le.trans (d.level_le hj (Nat.le_succ j) h)) hz.1
  have hY := d.charged_hits hr hsafe hπ hw ((Nat.cast_le.mpr hp₂).trans hn)
    hcert hM hA hX hx (fun a ha ha' => hd a ha (ha'.trans_le hp₂)) p.2
  have htime : a.S = s.grid.t (i+1) := by
    change RealAxis.HeatSymbol.time (-s.grid.logPoint (i+1)) = _
    rw [Mesh.logPoint_time,min_eq_left hi]
  have hg := d.pulse_radii h hπ hp₁ hw ((Nat.cast_le.mpr hp₂).trans hn) hi.le hφ hm hdep ha
    (S:=a.S) (s.grid.onArc hi.le (s.grid.arc_right i)).before (htime.trans_le hb.2.2.2.2)
  have h₁ : 1 ≤ (⌊A⌋₊:ℝ) := by exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith : 1 ≤ A)
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hX) (Real.exp_pos _)
  have hh := d.pulse_local hs hπ X hp₁ hi (s.grid.arc_right i) h₁ p hg hγ hL hp
    hY hV hU (hE hi.le (s.grid.arc_right i) hτ) hv hprice
    ((balancing_norm s.pos.le hx).trans hX) hK hχ hH
  rw [←htime]
  exact hh.mono_measure (Measure.restrict_mono he' le_rfl)

end Board
end Gauge
end Critical.Shield.Method.Vary

