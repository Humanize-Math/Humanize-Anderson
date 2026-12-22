import Critical.TransitFineLegs

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFineScaleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot
namespace Slice
variable {i d : ℕ}

theorem growth (s : Gauge W φ m B A) (hj : j < s.grid.k) :
    s.grid.t (j+1) ≤ 2*s.grid.t j :=
  (s.grid.step j hj).2.trans (mul_le_mul_of_nonneg_right
    (by linarith only [q.setup.small,q.setup.step]) (s.grid.pos _).le)

theorem scales (s : Gauge W φ m B A) (hi : i ≤ j) (hj : j < s.grid.k) :
    s.grid.t (j+1) ≤ 2^(j-i)*s.grid.t (i+1) := by
  induction hi with
  | refl => simp
  | @step l h ih =>
    rw [Nat.succ_sub h,pow_succ',mul_assoc]
    exact (growth s hj).trans (mul_le_mul_of_nonneg_left (ih (Nat.lt_of_succ_lt hj)) (by norm_num))

def stamp (s : Gauge W φ m B A) (i : ℕ) :=
  s.grid.t (i+1)/16/(⌊A⌋₊:ℝ)^2

theorem stamp_pos (s : Gauge W φ m B A) (i : ℕ) : 0 < stamp s i :=
  div_pos (div_pos (s.grid.pos _) (by norm_num)) (sq_pos_of_pos s.rolling_good.2.1.1)

theorem stamp_start (s : Gauge W φ m B A) (hi : i < s.grid.k) :
    stamp s i ≤ s.grid.t i/(⌊A⌋₊:ℝ)^2 :=
  div_le_div_of_nonneg_right (by linarith only [growth s hi,s.grid.pos i]) (sq_nonneg _)

theorem stamp_le (s : Gauge W φ m B A) (ha : 4 ≤ A) :
    stamp s i ≤ s.grid.t (i+1)/16 := by
  have hn : 2 ≤ (⌊A⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one A,ha]
  exact div_le_self (div_nonneg (s.grid.pos _).le (by norm_num)) (by nlinarith only [hn])

theorem price_shift (s : Gauge W φ m B A) (hj : j < s.grid.k) :
    Shot.price s i j ≤ ((j-i:ℕ):ℝ)*(q.setup.M/s.grid.t (i+1)) := by
  refine (Finset.sum_le_card_nsmul _ _ (q.setup.M/s.grid.t (i+1)) ?_).trans_eq ?_
  · intro l hl
    have hu := Finset.mem_Ico.mp hl
    exact div_le_div_of_nonneg_left q.setup.nonneg (s.grid.pos _)
      (s.grid.increasing (Nat.succ_le_succ hu.1) (hu.2.trans hj))
  rw [nsmul_eq_mul,Nat.card_Ico]

def scaleCost (q : Plan β) (C : ℝ) :=
  C + ((q.setup.M + 4)*(C/β))

theorem scaleCost_pos (q : Plan β) (hC : 0 ≤ K) : 0 ≤ scaleCost q K := by
  have hb := q.beta
  have hm := q.setup.nonneg
  unfold scaleCost
  positivity

theorem prep_bound {a b P C : ℝ} (q : Plan β) (hc : 0 ≤ C)
    (hb : 0 < b) (hba : b ≤ a) (ha : a ≤ 2^d*b)
    (hu : P ≤ (d:ℝ)*(q.setup.M/b)) :
    C + ((P+(2/a+2/b)) * (a/β*C)) ≤ scaleCost q C * 4^d := by
  have hg := q.beta
  have hM := q.setup.nonneg
  have hs := hb.trans_le hba
  have hd : (d:ℝ) ≤ 2^d := by exact_mod_cast (Nat.lt_two_pow_self (n:=d)).le
  have h₁ : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
  have h₂ : (1:ℝ) ≤ 4^d := one_le_pow₀ (by norm_num)
  have hr : P+(2/a+2/b) ≤ 2^d*((q.setup.M+4)/b) := by
    refine le_trans (add_le_add (hu.trans (mul_le_mul_of_nonneg_right hd (by positivity)))
      (add_le_add (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hb hba) le_rfl)) ?_
    have h₃ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 4/b by positivity)
    rw [add_div,mul_add]
    rw [←add_div, show (2:ℝ)+2 = 4 by norm_num]
    exact add_le_add le_rfl (by simpa only [one_mul] using h₃)
  unfold scaleCost
  rw [add_mul C]
  refine add_le_add (le_mul_of_one_le_right hc h₂) ?_
  refine (mul_le_mul hr (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right ha hg.le) hc) (by positivity) (by positivity)).trans_eq ?_
  rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
  field_simp
  ring

end Slice


end Gauge
end Critical.Shield.Method.Vary
