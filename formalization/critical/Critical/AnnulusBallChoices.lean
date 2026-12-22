import Critical.AnnulusBallRestart

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallChoicesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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

variable {i l n f o : ℕ} {η b ε D κ : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)

theorem site_paid (hk : k ≤ endIndex) (hl : l < s.grid.k) (hi : i < l)
    (z : ℕ → Ω) (x : UnitTorus) (Z : ℝ) :
    (σ₀)*(h₀).fixedCost hl hi z (v₀) (d.beforeFace hk X i z) x η Z =
      ‖X.2.2.2‖ + d.prePrice hk X l (hi.trans hl) η Z z x := by
  rw [fixedCost,prePrice,←slope_matrix w A (r₀) X]
  dsimp only [earlyOperator,area]
  rw [add_assoc,mul_add]

/-- At each spatial site the selected earlier face is the same for all
directions. The reference correction is displayed as a separate source. -/
theorem choices (hk : k ≤ endIndex) (hl : l < level s N θ k) (ho : d.complete X)
    (hf : 1 ≤ f) (ht : A^(window)*s.grid.t 0 ≤ t₀)
    (he : 0 ≤ ε) (hb : 0 ≤ b) (hp : PreparedWindow s (window) n b K η C ε D κ o) :
    ∃ pick : Fin (2*n+1) → ℕ, ∃ hi : ∀ a, pick a < l,
      (∀ a, A^f*s.grid.t (pick a+1) ≤ t₀ ∧ t₀ ≤ A^(window)*s.grid.t (pick a+1)) ∧
      ∀ᵐ z ∂d.pointLaw k,
        Cloud.CompactPast s.grid (fun r => (h₀).mask r z) (level s N θ k) n (window) A →
        ∀ x : UnitTorus, ∃ a : Fin (2*n+1), ∀ Z : ℝ,
        (∀ r ∈ Finset.Icc (pick a) l, ‖d.beforeFace hk X (pick a) z r‖ ≤ Z) →
        d.sensor (X:=X) hk l z x ≤
          A^(raise)*‖X.2.2.2‖ +
          A^(raise)*d.prePrice hk X l
            ((hi a).trans (hl.trans_le (s.scheduled d.fit d.small hk).bound)) η Z z x +
          d.recent hk X (pick a) l z x := by
  have hl' : l < s.grid.k := hl.trans_le (s.scheduled d.fit d.small hk).bound
  obtain ⟨pick,hp₀,hm⟩ := (h₀).warm_pair (J:=n) (d:=f) hl' hl.le ht
  refine ⟨pick,fun i => (hp₀ i).1,fun i => (hp₀ i).2,?_⟩
  have hr := ae_all_iff.mpr (fun i => d.rolled hk ho hl.le (pick i))
  have hs : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  filter_upwards [hr] with z hz
  intro hc x
  obtain ⟨a,ha⟩ := hm x z z hc hc
  refine ⟨a,?_⟩
  intro Z hZ
  have hh : A*s.grid.t (pick a+1) ≤ t₀ := (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by linarith only [s.large] : 1 ≤ A) (by omega : f ≠ 0))
    (s.grid.pos (pick a+1)).le).trans (hp₀ a).2.1
  have hu := (h₀).local_cascade hl' (hp₀ a).1 z (v₀) (d.beforeFace hk X (pick a) z)
    he hb hp hl.le hh (hp₀ a).2.2 hc x (ha z (.inl rfl)) (hz a) hZ
  refine (d.pause_sensor (X:=X) hk hl' (pick a) z x).trans
    (add_le_add ((mul_le_mul_of_nonneg_left hu hs.le).trans_eq ?_) le_rfl)
  rw [mul_left_comm,d.site_paid hk hl' (hp₀ a).1 z x Z,mul_add,pow_mul]

end Board
end Gauge
end Critical.Shield.Method.Vary

