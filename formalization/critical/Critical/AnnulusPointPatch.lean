import Critical.AnnulusPointCharges
import Critical.AnnulusPointColumn

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointPatchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 185000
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


open Shot.Backheat

def Edge (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (x : UnitTorus) (R E : ℝ) :=
  ∃ u : UnitTorusDomain, Screen.Supported u (testing R x) ∧
    ‖a.G z (Shot.Backheat.pulse a x) - (u:UnitTorusL2)‖ ≤ a.S*E

def patchBill (β t Z E M : ℝ) :=
  4*t*(Reading.pulseCost/β*(Z*E+M*(Reading.pulseCost/β+E)))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem patch_jump {i k : ℕ} (a : Contact (ℕ → Ω) β) (h : s.Room w)
    (z : ℕ → Ω) (x : PT) (v : Input) (V : ℕ → Op) {R E : ℝ} {M : ℕ → ℝ}
    (hu : a.S ≤ 1) (hi : i ≤ k) (hm : h.ActiveMajor z v V x.2 R i k M)
    (ht : Edge a z x.2 R E) (hv : h.Follows z v V i k) :
    ‖Reading.jump a z (V k-V i) x‖ ≤
      patchBill β a.S ‖V k-V i‖ E (Room.payment s i k M) := by
  obtain ⟨u,hs,hh⟩ := ht
  apply Reading.jump_right a z hu
  have he := h.patch_bound z v V hm hs (Reading.column_budget a z hu x.2) hh
    (h.charges z v V hv hi le_rfl)
  exact he.trans_eq (by ring)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem edge_constants (q : Plan β) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
    ∀ {m : Method q.setup} {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {k : ℕ} (hk : k < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc k),
      let a := h.contact hk.le hy
      2*Real.pi*Real.sqrt a.S ≤ 1 →
      ∀ (z : ℕ → Ω) (x : UnitTorus) (R : ℝ),
        Edge a z x R (Real.sqrt (C*Real.exp (-d*(R/Real.sqrt a.S))/(10*q.setup.δ))) := by
  obtain ⟨K,_,hk⟩ := pulse_weight (by norm_num : (0:ℝ) ≤ 1)
  obtain ⟨C,d,hC,hd,h⟩ := pulse_ritz (W:=W) (φ:=φ) (B:=B) q zero_lt_one hk
  refine ⟨C,d,hC,hd,?_⟩
  intro m A s w h₁ k hk y hy a hp z x R
  exact h₁.shot_ritz hk hy z (mul_pos hC (Real.exp_pos _)).le
    (h h₁ hk hy (h₁.shot_unit hk hy) hp z x R)

end Board
end Gauge
end Critical.Shield.Method.Vary
