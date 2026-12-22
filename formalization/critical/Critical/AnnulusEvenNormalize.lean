import Critical.AnnulusEvenAll

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEvenNormalizeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



def balancing (w : Input) (A r : ℝ) (X : TangentV) :=
  if forward r w.2.1.2.1 X = 0 then 1
  else max |X.1| (‖forward r w.2.1.2.1 X‖ / Real.exp (8*A))

theorem balancing_pos (w : Input) (A r : ℝ) (X : TangentV) :
    0 < balancing w A r X := by
  unfold balancing
  split
  · exact zero_lt_one
  rename_i h
  exact lt_max_of_lt_right (div_pos (norm_pos_iff.mpr h) (Real.exp_pos _))

theorem balancing_actual {r : ℝ} (_hx : X.1 = 1) :
    balancing w A r X = scaling w A r X := rfl

theorem balancing_norm {r : ℝ} (ha : 0 ≤ A) (hn : forward r w.2.1.2.1 X ≠ 0) :
    balancing w A r X ≤ ‖forward r w.2.1.2.1 X‖ := by
  rw [balancing,if_neg hn]
  refine max_le ?_ (div_le_self (norm_nonneg _) (Real.one_le_exp_iff.mpr (by positivity)))
  have hh := norm_fst_le (forward r w.2.1.2.1 X)
  change ‖-X.1‖ ≤ _ at hh
  rwa [norm_neg,Real.norm_eq_abs] at hh

theorem normal_price {r : ℝ} (ha : 0 ≤ A) (hh : 1 ≤ ‖forward r w.2.1.2.1 X‖) :
    scaling w A r X ≤ ‖forward r w.2.1.2.1 X‖ :=
  balancing_norm ha (norm_pos_iff.mp (zero_lt_one.trans_le hh))

theorem actual_price {r : ℝ} (ha : 0 ≤ A) (hx : X.1 = 1) :
    scaling w A r X ≤ ‖forward r w.2.1.2.1 X‖ := by
  rw [←balancing_actual hx]
  apply balancing_norm ha
  intro he
  have hu := congrArg Prod.fst he
  change -X.1 = 0 at hu
  linarith only [hu,hx]

theorem row_ceiling {p : ℕ} (X : TangentV) (k i : ℕ) (u : UnitTorus) :
    Even.Bound ν₀ p ((d.walk X k i).read u) (Real.exp (10*A)) := by
  have hme : Measurable ((d.walk X k i).read u) :=
    (d.walk X k i).measured.comp (measurable_const.prodMk measurable_id)
  refine (Even.Bound.constant (le_of_eq
    (Real.norm_of_nonneg (Real.exp_pos (10*A)).le))).major hme.aestronglyMeasurable ?_
  exact .of_forall fun z => by
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (d.walk X k i).bound u z

theorem response_ceiling {p : ℕ} (hn : p ≠ 0) (hk : k ≤ endIndex) (X : TangentV)
    (hg : ∀ l ≤ s.grid.k, (Room.motionBudget s:ℝ)*
      ‖(h₀).combined (coord (endLevel+1)) l‖ ≤ (β/2)^2 * Shot.speed m A)
    (ha : annularGain A p ≤ Real.exp (13*A)) (l : ℕ) (hl : l ≤ s.grid.k) :
    Even.Capped ν₀ (2*p) (d.U hk X l)
      (Real.exp ((historyExponent m+39)*A)*scaling w A (r₀) X) := by
  have hc : 0 < scaling w A (r₀) X := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hp : 0 ≤ (β/2)^2 * Shot.speed m A :=
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hv : (β/2)^2 * Shot.speed m A ≤ Real.exp ((historyExponent m+16)*A) :=
    mul_le_of_le_one_left (Real.exp_pos _).le (by nlinarith only [q.setup.short,q.beta])
  have hd := mul_nonneg (Real.exp_pos (10*A)).le hc.le
  refine (d.response_high hn hk X hp hd hg ?_ l hl).mono ?_
  · intro i _ t
    rw [mul_div_cancel_right₀ _ hc.ne']
    exact d.row_ceiling _ _ _ _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hv ha
    (annularGain_nn _ _) (Real.exp_pos _).le) hd).trans_eq ?_
  rw [←mul_assoc,←Real.exp_add,←Real.exp_add]
  ring_nf

end Board
end Gauge
end Critical.Shield.Method.Vary

