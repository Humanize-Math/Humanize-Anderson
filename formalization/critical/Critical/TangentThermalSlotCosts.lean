import Critical.TangentThermalSilentLocal
import Critical.TangentThermalSilentRadii
import Critical.TangentThermalFreshCharge
import Critical.AnnulusBallZero
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalSlotCostsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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

variable {t γ : ℝ} {D : ℕ}

local instance terminalSlotSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance terminalSlotBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

def ActiveCharge (c : ℝ) (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l) : Prop :=
  ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-128*((|c|+16)*A)) ∧
    ∀ᵐ z ∂(ν₀).restrict ((h₀).safe l), z ∉ E →
      (h₀).frozenGood l z ∧ (h₀).frozenNoise (π₀) l z = (h₀).jointRate (π₀) l z ∧
      (h₀).EnergyBound (π₀) l (silentSize A) z ∧
      HeatCharge ((h₀).contact hl ht) z s.startTime A (silentSize A) heatConst

def slotPower (r : ℕ) := (4*(4*(r+2)+3)+15)+(r+1+13)+1

def EntryCost (q : Plan β) (o : ℕ) (A c c' γ : ℝ) :=
  ∀ {l : ℕ} {S H : ℝ}, (l:ℝ) ≤ q.setup.loss.K*A →
      0 < S → S ≤ 1 → 0 ≤ H →
      linePrice q l (silentSize A) (silentSize A)/S^3*(A^o*H) +
        3*gateError A γ * (2*(Real.exp (c*A)*H) + Real.exp (c'*A)*(A^o*H)) +
        Real.exp A^14*(2*(Real.exp (c*A)*H)*Real.exp (-(7*((|c|+16)*A)))) ≤
        Real.exp (A/4000)*H/S^3/2

theorem inert_change (hv : forward (r₀) w.2.1.2.1 X = 0)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex) (hl : l ≤ s.grid.k)
    (a : Contact (ℕ → Ω) β) (hu : a.S ≤ 1) (p : Ends) :
    Capped ν₀ 16 (Shot.changeJet a 0 (d.changeResponse X hi hk l) p) 0 := by
  have hh : d.Scalable X 0 0 := d.inert (p:=128) (c:=0) hv (H:=0) le_rfl
  obtain ⟨Y,hY,hy⟩ := hh.change128 hi hk hl
  have ht := release_supply (μ:=ν₀) a hu (d.changeResponse X hi hk l) p
    ⟨Y,hY.limit (by decide : 16 ≤ 128),hy⟩
  simpa only [mul_zero] using ht

theorem active_entry (hs : d.SafeCost) (hc : d.Certified) (hw : w ∈ Plate β J A)
    (hr : d.Retention) (hh : Regime C N θ)
    (hj : j+2 ≤ endIndex) (hi : i ≤ j) (hi' : j ≤ i+r)
    (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l)
    (hu : t ∈ Icc (rtime (j+1)) (rtime (j+2))) (p : Ends)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A)
    (hdep : m.dependency ≤ A) (ha : 12 ≤ A) (hM : |M| ≤ A) (hn : (j:ℝ) ≤ A)
    (hA : Price A (4*(r+2)+3) 16)
    (hγ : 0 ≤ γ) (hp : (h₀).Port hl ht γ)
    (hV : d.Scalable X H c)
    (hX : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H) (hH : 0 ≤ H)
    (hd : ∀ a, i ≤ a → a < j → (load₀).D a X ≤ A^(r+1)*H)
    (hU : ∀ z, ‖(h₀).jointRate (π₀) l z‖ ≤ Real.exp (L*A))
    (hE : d.ActiveCharge c hl ht) (hK : EntryCost q (slotPower r) A c L γ) :
    let hk : j ≤ endIndex := by omega
    let V := d.changeResponse X (hi.trans hk) hk l
    Capped ((ν₀).restrict ((h₀).safe l)) 16
      (Shot.changeJet ((h₀).contact hl ht) 0 V p) (Real.exp (A/4000)*H/(radiusTime t)^3/2) := by
  intro hk V
  have ht' := (h₀).observation_time hl ht
  have ht'' : radiusTime t ≤ 1 := ((h₀).true_arc_time hl ht).symm.le.trans ht'
  have hS := Alarm.Mass.pos t
  by_cases hx : forward (r₀) w.2.1.2.1 X = 0
  · exact ((d.inert_change hx (hi.trans hk) hk hl _ ht' p).mono
      (by positivity)).mono_measure Measure.restrict_le_self
  obtain ⟨E,hE,he,h⟩ := hE
  have hY := d.charged_hits hr hs hk hw hn hc hM hA hX hx hd p.2
  have hg := d.thermal_radii hh hj hi hi' hw hn hl hφ hm hdep ha hu ht
  have h₁ : 1 ≤ (⌊A⌋₊:ℝ) := by exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith : 1 ≤ A)
  exact (d.local_change hk X hi hl ht h₁ p hg hγ hp hY hV hU hE he h).mono
    (hK ((Nat.cast_le.mpr hl).trans s.grid.count) hS ht'' hH)

end Board
end Gauge
end Critical.Shield.Method.Vary
