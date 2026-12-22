import Critical.TangentSlotRadii
import Critical.TangentThermalSilentRadii
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotSilenceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotSilenceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotSilenceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem muted_radius (hi : i < s.grid.k) (ha : m.dependency ≤ A) :
    5*(A^4*(t₀)) + m.cost s.grid (⌊A⌋₊:ℝ) i ≤ A^8*(t₀) := by
  have hh := null_upper (s:=s) hi.le ha
  have hs : 0 ≤ Room.saved (s:=s) i := by unfold Room.saved; positivity
  have h₁ : 1 ≤ A := by linarith only [s.large]
  have hw : 5*A^4+6*A^2 ≤ A^8 := by
    have hu := pow_le_pow_right₀ h₁ (show 2 ≤ 4 by decide)
    have hv := mul_le_mul_of_nonneg_left (show 11 ≤ A by linarith only [s.large])
      (show 0 ≤ A^4 by positivity)
    rw [←pow_succ] at hv
    refine le_trans ?_ (hv.trans (pow_le_pow_right₀ h₁ (show 4+1 ≤ 8 by decide)))
    linarith only [hu]
  unfold nullRadius at hh
  have ht := Real.sqrt_le_sqrt (s.grid.increasing (Nat.le_succ i) hi)
  linarith only [hs,hh,mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg (s.grid.t (i+1))),
    mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 6*A^2)]

theorem paused_silent (hk : k ≤ endIndex) (X : TangentV)
    (hi : i < s.grid.k) (hw : w ∈ Plate β J A) (nh : (k : ℝ) ≤ A)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    {f : ℕ} (hf : 60 ≤ f) (ht : A^f*s.grid.t (i+1) ≤ s.grid.t (l+1)) (x : UnitTorus) :
    let V := (d.motion ((pause_le s N θ k i).trans hk) X).perturb
    ∀ᵐ z ∂twins W (Metric.closedBall x (sensorRadius s l)), (h₀).frozenGood i z.1 →
      ∀ a : UnitTorus, ∀ u v : Dᵣ, Screen.Supported u (testing (A^4*(t₀)) a) →
        Screen.Supported v (testing (A^4*(t₀)) x) →
        ⟪(u:H₀),(h₀).frozenNoise (π₀) i z.1 (V.average volume z.1 - V.average volume z.2)
          (v:H₀)⟫_ℂ = 0 := by
  intro V
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.le_floor (show ((1:ℕ):ℝ) ≤ A by push_cast;linarith only [s.large]))
  have hr : Real.sqrt (s.grid.t i) ≤ A^4*(t₀) :=
    (Real.sqrt_le_sqrt (s.grid.increasing (Nat.le_succ i) hi)).trans
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (show 1 ≤ A by linarith only [s.large])))
  let U := Metric.closedBall x (sensorRadius s l)
  have he := (Twin.first ν₀ (OffBall.rawInfo W U).le).quasiMeasurePreserving
  filter_upwards [d.paused_same hk X hi hw nh hφ hm hf ht x,
    he.ae ((h₀).muted_noise (π₀) hi.le hn),he.ae ((h₀).telescope_noise (π₀) hi.le)]
    with z hz hv hs
  intro hg a u v hu hh
  let D := V.average volume z.1 - V.average volume z.2
  have hmute := hv hg D x (5*(A^4*(t₀))) (fun b hb y hy =>
    hz b hb y (hy.trans (muted_radius (s:=s) hi ha)))
  exact silent_cross hi.le hr hmute _ (fun j => (h₀).incidence (π₀) j z.1 D)
    (hs hg D i le_rfl) hu hh

end Board
end Gauge
end Critical.Shield.Method.Vary

