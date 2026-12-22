import Critical.TransitFineCycle
import Critical.TransitSparseAsymptotic

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFineSlabsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Slice
open Shot.Sparse

def span (m : Method q.setup) (K A : ℝ) := β*A/(1600*multiplier m K)

def width (m : Method q.setup) (K A : ℝ) := ⌊span m K A⌋₊+1

def stations (m : Method q.setup) (K : ℝ) := 1600*multiplier m K*q.setup.loss.K/β

theorem finite_stations (s : Gauge W φ m B A) (K : ℝ) {a j : ℕ}
    (ha : a ≤ j) (hj : j ≤ s.grid.k) :
    ∃ r : ℕ, (r:ℝ) ≤ stations m K ∧
      a+r*width m K A ≤ j ∧ ((j-(a+r*width m K A):ℕ):ℝ) ≤ span m K A := by
  let d := width m K A
  have hd : 0 < d := Nat.succ_pos _
  let r := (j-a)/d
  have hm : r*d ≤ j-a := Nat.div_mul_le_self _ _
  have hx : j - (a+r*d) < d := by
    have hu := Nat.mod_add_div (j-a) d
    rw [mul_comm d] at hu
    change (j-a)%d+r*d = _ at hu
    have hv := Nat.mod_lt (j-a) hd
    omega
  refine ⟨r,?_,by change a+r*d ≤ j;omega,?_⟩
  · have h₀ : 0 < multiplier m K := lt_of_lt_of_le (by norm_num) (multiplier_min m K)
    have h₁ : (r:ℝ)*span m K A ≤ q.setup.loss.K*A := calc
      _ ≤ (r:ℝ)*d := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        unfold d width
        rw [Nat.cast_add,Nat.cast_one]
        exact (Nat.lt_floor_add_one _).le
      _ ≤ _ := by
        rw [← Nat.cast_mul]
        exact (Nat.cast_le.mpr (hm.trans ((Nat.sub_le _ _).trans hj))).trans s.grid.count
    unfold span at h₁
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at h₁
    rw [stations,le_div_iff₀ q.beta]
    exact le_of_mul_le_mul_right (by linarith only [h₁]) s.pos
  · exact (Nat.cast_le.mpr (Nat.le_of_lt_succ hx)).trans
      (Nat.floor_le (div_nonneg (mul_nonneg q.beta.le s.pos.le)
        (mul_nonneg (by norm_num) (le_trans (by norm_num) (multiplier_min m K)))))

def levelBudget (β A : ℝ) (v : Input) :=
  Real.exp (β*A/800)*(‖kinetic v.2.1‖+Real.exp (-A/9))

theorem absorb (m : Method q.setup) (K : ℝ) (v : Input) {l : ℕ}
    (ha : 1600*Board.sensorCost q K/β ≤ A) (hl : (l:ℝ) ≤ span m K A) :
    (1+Board.sensorCost q K)*((multiplier m K)^l*levelBudget β A v) ≤
      markedAllowance β A v := by
  have h₀ : 0 < multiplier m K := lt_of_lt_of_le (by norm_num) (multiplier_min m K)
  rw [span,le_div_iff₀ (by positivity)] at hl
  have h₁ := (div_le_iff₀ q.beta).mp ha
  have h₂ : (1+Board.sensorCost q K)*((multiplier m K)^l*Real.exp (β*A/800)) ≤
      Real.exp (β*A/400) := by
    have h₃ := Board.sensorCost_nn q K
    have h₄ : multiplier m K ≤ Real.exp (multiplier m K) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    refine (mul_le_mul (by rw [add_comm];exact Real.add_one_le_exp _)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀.le h₄ l) (Real.exp_pos _).le)
      (by positivity) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [h₁,hl])
  simpa only [levelBudget,markedAllowance,allowance,mul_assoc] using
    mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ ‖kinetic v.2.1‖+Real.exp (-A/9) by positivity)

end Slice

end Gauge
end Critical.Shield.Method.Vary
