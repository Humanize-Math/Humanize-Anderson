import Critical.TangentSlotReturn
import Critical.TangentSlotWarmBound
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPulseEstimateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotPulseEstimateSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPulseEstimateBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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



omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pulse_estimate (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (p : PT)
    (U V : (ℕ → Ω) → Op) {D γ L : ℝ} (hd : 0 < D) (hγ : 0 < γ) (hl : 0 ≤ L)
    (ha : a.S ≤ 1) (hx : WarmLeg a z p.1 A D γ) (hy : WarmLeg a z p.2 A D γ)
    (he : ∀ u : UnitTorusDomain, Screen.Supported u (testing (A^2*Real.sqrt a.S) p.2) →
      ‖(V z - U z) (u:H₀)‖ ≤ L/a.S*‖(u:H₀)‖) :
    ‖pulseChange a U V p z‖ ≤ (2*D^2*L+D^2*Real.exp (-(γ*A^2))*‖V z-U z‖)/a.S^3 := by
  let f := fun y => a.G z (normalPulse a y)
  let ε := Real.exp (-(γ*A^2))
  have hs := a.positive
  have hh : ε ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  obtain ⟨hb,u,hu,hu'⟩ := hy
  have hn : ‖(u:H₀)‖ ≤ 2*D/a.S := by
    calc
      _ ≤ ‖f p.2 - (u:H₀)‖ + ‖f p.2‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le (f p.2) (f p.2 - (u:H₀)) |>.trans_eq
          (add_comm _ _)
      _ ≤ D/a.S*ε+D/a.S := add_le_add hu' hb
      _ ≤ D/a.S*1+D/a.S := add_le_add_right (mul_le_mul_of_nonneg_left hh (show 0 ≤ D/a.S by positivity)) _
      _ = _ := by ring
  have hh' : ‖(V z - U z) (f p.2)‖ ≤ L/a.S*(2*D/a.S)+‖V z-U z‖*(D/a.S*ε) := by
    rw [←sub_add_cancel (f p.2) (u:H₀),map_add]
    refine (norm_add_le _ _).trans ?_
    rw [add_comm]
    exact add_le_add ((he _ hu).trans (mul_le_mul_of_nonneg_left hn (by positivity)))
      (((V z-U z).le_opNorm _).trans (mul_le_mul_of_nonneg_left hu' (norm_nonneg _)))
  refine (norm_inner_le_norm (f p.1) ((V z-U z) (f p.2))).trans ?_
  refine (mul_le_mul hx.1 hh' (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = (2*D^2*L+D^2*ε*‖V z-U z‖*a.S)/a.S^3 := by field_simp; ring
    _ ≤ _ := by
      have hp : 0 ≤ ε := (Real.exp_pos _).le
      exact div_le_div_of_nonneg_right
        (add_le_add_left (mul_le_of_le_one_right (show 0 ≤ D^2*ε*‖V z-U z‖ by positivity) ha) _) (by positivity)

end Board
end Gauge
end Critical.Shield.Method.Vary
