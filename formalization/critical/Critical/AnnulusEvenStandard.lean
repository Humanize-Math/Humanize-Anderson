import Critical.AnnulusEvenAbsorb

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEvenStandardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 120000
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



def SafeCost (d : Board s w N θ M) : Prop :=
  ∀ j ≤ endIndex, (ν₀).real ((d.room.self_of_nhds).safe (level s N θ j))ᶜ ≤
    Real.exp (-(crudePrice m + 2)*A)

theorem local_128 (X : TangentV) {Y : ℝ} (hh : 0 ≤ H)
    (ht : d.JetCap X K) (hk₀ : 0 ≤ K) (hs : d.SafeCost)
    (hg : ∀ l ≤ s.grid.k, (Room.motionBudget s:ℝ)*
      ‖(h₀).combined (coord (endLevel+1)) l‖ ≤ (β/2)^2 * Shot.speed m A)
    (hr : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (ha : annularGain A 64 ≤ Real.exp (13*A))
    (hD : ∀ i ≤ endIndex, (load₀).D i X ≤ Real.exp (3*A)*H)
    (hy : Real.exp ((historyExponent m+50)*A)*H ≤ Y)
    (hb : initialBill s (forward (r₀) w.2.1.2.1 X) K ≤ Y)
    (hk : k ≤ endIndex) (l : ℕ) (hl : l ≤ s.grid.k) :
    Even.Capped ν₀ 128 (d.U hk X l) Y := by
  let v := forward (r₀) w.2.1.2.1 X
  have hn := (mul_nonneg (Real.exp_pos _).le hh).trans hy
  have hp : 0 ≤ (β/2)^2 * Shot.speed m A :=
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hv : (β/2)^2 * Shot.speed m A ≤ Real.exp ((historyExponent m+16)*A) :=
    mul_le_of_le_one_left (Real.exp_pos _).le (by nlinarith only [q.setup.short,q.beta])
  have hm : (β/2)^2 * Shot.speed m A * annularGain A 64 ≤
      Real.exp ((historyExponent m+29)*A) := by
    refine (mul_le_mul hv ha (annularGain_nn _ _) (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add]
    ring_nf
  have hu := fund_nonneg (A:=A) (v:=historyExponent m) hh hn
  induction k using Nat.strong_induction_on generalizing l with
  | h k ih =>
    refine (d.response_128 hk X hp hu hg ?_ l hl).mono
      ((mul_le_mul_of_nonneg_right hm hu).trans
        (fund_bound (d.fit.positive.le.trans d.fit.low) hh hy))
    intro i hi u
    let j₀ := hi.le.trans hk
    let p := s.scheduled d.fit d.small j₀
    have hh₁ := ih i hi j₀ _ p.bound
    have hn' := d.penalty_nn i
    have ht' := (d.reading_nonnegative X i j₀).1
    have hp' : 0 ≤ initialBill s v K :=
      mul_nonneg (add_nonneg (kineticCost_nn s) hk₀) (norm_nonneg _)
    refine (d.row_local hk X hi ht hh₁ u).mono ?_
    refine div_le_div_of_nonneg_right ?_ (Shot.factor_pos _ _ _ _).le
    exact mul_le_mul (radius_debit d.fit j₀)
      (add_le_add (mul_le_mul_of_nonneg_left (hD _ j₀) (by norm_num))
      (mul_le_mul (d.penalty_bound _ hr (hs _ j₀)) (add_le_add hb le_rfl)
        (add_nonneg hp' hn) (Real.exp_pos _).le))
      (add_nonneg (mul_nonneg (by norm_num) ht')
        (mul_nonneg hn' (add_nonneg hp' hn))) (Real.exp_pos _).le

end Board
end Gauge
end Critical.Shield.Method.Vary

