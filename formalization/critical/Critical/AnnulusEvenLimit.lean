import Critical.AnnulusEvenFund

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEvenLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



theorem radius_debit (h : Fit N A θ) (hj : j ≤ endIndex) :
    ((rad j)^8)⁻¹ ≤ Real.exp (16*A) := by
  have hh : -A ≤ Tangent.Radii.phase N A θ j := by
    refine le_trans (b:=Tangent.Radii.phase N A θ 0) ?_ ?_
    · rw [h.time_zero]
      exact le_add_of_nonneg_right (div_nonneg (Real.log_nonneg h.positive.le) (by norm_num))
    unfold Tangent.Radii.phase
    rw [Nat.cast_zero,sub_zero]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (sub_le_self _ (Nat.cast_nonneg _)) h.width.le) _
  have hx : Real.exp (-(2*A)) ≤ rad j := by
    refine le_trans ?_ (h.brackets hj).1
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    have ht : 2 ≤ Real.exp A := by linarith only [h.positive,h.low,Real.add_one_le_exp A]
    exact (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans (by
      rw [←Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hh]))
  refine (inv_anti₀ (pow_pos (Real.exp_pos _) _) (pow_le_pow_left₀
    (Real.exp_pos _).le hx 8)).trans_eq ?_
  rw [←Real.exp_nat_mul,←Real.exp_neg]
  push_cast
  ring_nf

theorem peak_weight (p : Tangent.Budget) (hj : j ≤ p.J) : p.W j ≤ 1 := by
  induction j with
  | zero => exact p.origin.le
  | succ j ih =>
    linarith only [p.shrink j hj,p.weight (j+1) hj,ih (Nat.le_of_succ_le hj)]

theorem charge_request (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (x X : TangentV) (hj : j ≤ endIndex) (hk : k ≤ endIndex) :
    let z := h.geometry d.fit hg hq
    let p := z.budget h.ready
    (load₀).D k X ≤ Real.exp (3*A)*d.request p z.size x X j := by
  intro z p
  let T := Real.exp A
  have ht : 1 ≤ T := Real.one_le_exp_iff.mpr s.pos.le
  have hr : (T^3)⁻¹ ≤ (r₀) := by
    unfold T
    rw [←Real.exp_nat_mul,←Real.exp_neg]
    push_cast
    exact (Real.exp_le_exp.mpr (by linarith only [d.fit.low])).trans d.fit.origin.1
  have hw : (Real.exp (3*A))⁻¹ ≤ p.W j := by
    simpa only [T,←Real.exp_nat_mul,Nat.cast_ofNat] using weight_lower ht hr (d.fit.pos hj)
      ((Real.log_nonpos_iff (d.fit.pos hj).le).mp ((d.radius_upper hj).trans
        (by linarith only [s.pos])))
  have he := Blocks.le_peak (p := p) (s := d.physicalReadings.series X) 0 (Nat.zero_le _)
  rw [p.origin,mul_one] at he
  have hp := (d.reading_nonnegative X 0 (Nat.zero_le _)).1.trans he
  have hl := Blocks.le_peak (p := p) (s := d.physicalReadings.series X) k hk
  have hz : 0 ≤ z.size := by
    change 0 ≤ w.2.1.2.1 * N^(-1/50:ℝ)
    have hn := zero_lt_one.trans_le h.ready.large
    positivity
  have hm : 0 ≤ Readings.size z.size x :=
    add_nonneg (mul_nonneg (abs_nonneg _) hz) (expense_nonneg _ _ _)
  rw [←inv_mul_le_iff₀ (Real.exp_pos _)]
  refine mul_le_mul hw ?_ (d.reading_nonnegative X k hk).1 (p.weight j hj).le
  exact (hl.trans (mul_le_of_le_one_right hp (peak_weight p hk))).trans
    (le_add_of_nonneg_left hm)

end Board
end Gauge
end Critical.Shield.Method.Vary

