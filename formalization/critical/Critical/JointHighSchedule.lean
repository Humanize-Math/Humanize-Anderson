import Critical.JointHighWeighted

/-! The retained family has already consumed exactly one sixteenth
of the squared fine radius. At raw starts there is no such cost. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


open Classical

def spent (b : Look Ω m) := if b.Late then radiusTime b.fine/16/radiusTime b.x else 0
def balance (b : Look Ω m) (j : ℕ) := 1/8*(b.pastTime j/radiusTime b.x)-b.spent
def width (b : Look Ω m) (j : ℕ) := if 0 < b.balance j then b.balance j else 1

theorem spent_small (b : Look Ω m) : 0 ≤ b.spent ∧ b.spent ≤ (b.N^(-20:ℝ))^2/16 := by
  unfold spent
  split
  · have hs := Mass.pos b.fine
    have hu := Mass.pos b.x
    refine ⟨by positivity,le_of_eq ?_⟩
    rw [radiusTime,fine,fineTime_eq,mul_pow,div_right_comm]
    exact congrArg (· / 16) (mul_div_cancel_right₀ _ hu.ne')
  · exact ⟨le_rfl,by positivity⟩

namespace Journey
variable (a : Journey v W φ L B J rates e K)
    (d : RareWeightedProbeFamily)

include a in
theorem spent_zero : Tendsto (fun n => (v n).spent) atTop (𝓝 0) := by
  have hh := (((tendsto_rpow_neg_atTop (show (0:ℝ) < 20 by norm_num)).comp a.large).pow 2).div_const 16
  rw [zero_pow (by decide : 2 ≠ 0),zero_div] at hh
  exact squeeze_zero (fun n => (v n).spent_small.1) (fun n => (v n).spent_small.2) hh

theorem balance_limit (j : ℕ) :
    Tendsto (fun n => (v n).balance j) atTop (𝓝 (1/8*a.depth j)) := by
  simpa only [sub_zero] using ((a.ratio j).const_mul (1/8)).sub a.spent_zero

include a in
theorem width_ok (j : ℕ) : ∀ᶠ n in atTop, (v n).width j = (v n).balance j :=
  ((a.balance_limit j).eventually (lt_mem_nhds (a.heat_pos j))).mono fun _ hn => if_pos hn

def endpoint (j R i : ℕ) : Endpoint where
  f := d.test R i
  compact := d.compact R i
  B := (d.lipschitz R i).choose
  regular := (d.lipschitz R i).choose_spec
  t := fun n => (v n).width j
  positive n := by unfold width; split <;> first | assumption | exact zero_lt_one
  final := 1/8*a.depth j
  pos := a.heat_pos j
  tendsto := (a.balance_limit j).congr' ((a.width_ok j).mono fun _ he => he.symm)

def left (n : ℕ) := let u := fromIndex n; a.endpoint d u.1 u.2.1 u.2.2.2.1

def right (n : ℕ) := let u := fromIndex n; a.endpoint d u.1 u.2.2.1 u.2.2.2.2

def statistic := family W φ v (a.left d) (a.right d)

theorem coordinate (j R Q i k : ℕ) :
    Endpoint.target (a.left d (Alarm.index (j,R,Q,i,k))) (a.right d (Alarm.index (j,R,Q,i,k))) =
      rareLinearDiagonal (a.heat_pos j) (1/8*a.depth j) (d.asLp R i) (d.asLp Q k) := by
  unfold left right
  rw [fromIndex_index]
  rfl

theorem matching {ρ : ℕ → ℕ} (ht : StrictMono ρ) (ω : ℕ → Space Ω) (h : EuclideanRealL2)
    (he : ∀ i, Tendsto (fun n => a.statistic d (ρ n) (ω n) i) atTop
      (𝓝 ⟪Endpoint.target (a.left d i) (a.right d i),h⟫_ℝ)) :
    Matches d (fun u n => a.statistic d (ρ n) (ω n) (Alarm.index u))
      (a.sub ht).heat_pos h := by
  intro j R Q i k
  have hh := he (Alarm.index (j,R,Q,i,k))
  rw [a.coordinate] at hh
  exact hh

end Journey
end PointCut.Look
end Critical.Shield.Method
