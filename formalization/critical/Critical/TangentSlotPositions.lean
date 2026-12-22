import Critical.TangentSlotProximity
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPositionsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotPositionsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPositionsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

variable {f b : ℕ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem gate_arc (hk : k ≤ endIndex) (hu : i < level s N θ k)
    (hb : b+2 = pause s N θ k i) :
    s.grid.logPoint (i+1) ∈ Icc (rtime (b+1)) (rtime (b+2)) := by
  have hh := pause_le s N θ k i
  have he : b+2 ≤ endIndex := hb.trans_le (hh.trans hk)
  constructor
  · have hl := pause_before (show b+1 < pause s N θ k i by omega)
    exact (s.scheduled d.fit d.small (Nat.le_of_succ_le he)).arc.2.trans
      (s.grid.logPoint_mono (Nat.succ_le_succ hl))
  have hl : i < level s N θ (b+2) := by
    rw [hb]
    rcases pause_ends s N θ k i with e|e
    · rwa [e]
    exact e.2
  exact (s.grid.logPoint_mono hl).trans (s.scheduled d.fit d.small he).arc.1

def StopBand (j r i b : ℕ) :=
  b ≤ j ∧ j ≤ b+r ∧ level s N θ b ≤ i ∧
  4*(rad b)^2 ≤ s.grid.t (i+1) ∧ s.grid.t (i+1) ≤ A^(4*(r+2))*(rad b)^2

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem band_choice (g : Regime C N θ) (hj : j < endIndex)
    (hN : 4 ≤ N) (hr : 2 ≤ θ*b) (hf : pdepth θ f ≤ r)
    (hd : historyWidth (2*n*b) ≤ f)
    (hl : l ∈ between s N θ j) (hi : i < l) (ht : s.grid.t (l+1) ≤ A^f*s.grid.t (i+1))
    (hn : r+2*n*b+2 < j) (p : PT) {z : ℕ → Ω}
    (hz : Cloud.CompactPast s.grid (fun r => (h₀).mask r z)
      (level s N θ (j+1)) n f A) :
    ∃ a : ℕ, ∃ ha : a ≤ j, StopBand (s:=s) (N:=N) (θ:=θ) j (r+2*n*b+2) i a ∧
      d.absent (ha.trans hj.le) i (s.grid.logPoint (i+1)) p z := by
  have hi' := hi.trans (d.between_lt hj hl)
  have he := hi.trans (Finset.mem_Ico.mp hl).2
  have hs := d.after_pause hj g hl hi' ht hf
  let v := pause s N θ (j+1) i - 2
  have hh := pause_le s N θ (j+1) i
  have hp : v+2 = pause s N θ (j+1) i := by unfold v; omega
  have hv : v+2 ≤ endIndex := hp.trans_le (hh.trans hj)
  have ht' := d.gate_arc hj he hp
  have ha := s.grid.arc_right i
  have hx : Cloud.CompactPast s.grid (fun r => (h₀).mask r z)
      (level s N θ (j+1)) n (historyWidth (2*n*b)) A := by
    intro k hk hk' x
    obtain ⟨F,hF,h⟩ := hz k hk hk' x
    refine ⟨F,hF,fun t ht h₁ => h t ht (h₁.trans ?_)⟩
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith only [s.large] : 1 ≤ A) hd) (s.grid.pos _).le
  obtain ⟨a,ha',hpa,hw⟩ := d.near_selection g hv hN hr (by omega) ht' hi' ha he.le p hx
  refine ⟨a,by omega,⟨by omega,by omega,pause_before (k:=j+1) (by omega),?_⟩,hw⟩
  have hb' := d.fee_ratio g hv ha' (r:=r+2*n*b+2) (by omega) ht'
  have hg : radiusTime (s.grid.logPoint (i+1)) = s.grid.t (i+1) := by
    have hu := s.grid.logPoint_time (i+1)
    rw [min_eq_left hi',RealAxis.HeatSymbol.time,neg_neg] at hu
    exact hu
  rw [hg,d.site_time] at hb'
  exact hb'

end Board
end Gauge
end Critical.Shield.Method.Vary
