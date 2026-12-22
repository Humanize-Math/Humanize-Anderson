import Critical.TransitPointBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPointScaleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


def backtime (s : Gauge W φ m B A) (x : ℝ) :=
  s.grid.t (s.grid.firstFace x) / ((⌊A⌋₊:ℝ)^2 + 32)

theorem backtime_pos (s : Gauge W φ m B A) (x : ℝ) : 0 < backtime s x :=
  div_pos (s.grid.pos _) (by positivity)

theorem backtime_le (s : Gauge W φ m B A) (x : ℝ) :
    backtime s x ≤ s.grid.t (s.grid.firstFace x)/(⌊A⌋₊:ℝ)^2 :=
  div_le_div_of_nonneg_left (s.grid.pos _).le (sq_pos_of_pos s.rolling_good.2.1.1)
    (le_add_of_nonneg_right (by norm_num))

theorem backtime_start : backtime s x ≤ (b₀).S/32 := by
  refine (div_le_div_of_nonneg_left (s.grid.pos _).le
    (by norm_num : (0:ℝ) < 32) (le_add_of_nonneg_left (sq_nonneg _))).trans ?_
  exact div_le_div_of_nonneg_right (s.grid.onArc r.bound r.arc).before (by norm_num)

theorem contact_exp : (a₀).S = Real.exp (2*y) := by
  change RealAxis.HeatSymbol.time (-y) = _
  rw [RealAxis.HeatSymbol.time,neg_neg,← Real.exp_nat_mul]
  norm_num

theorem later (hxy : x ≤ y) : (b₀).S ≤ (a₀).S := by
  rw [r.contact_exp h,p.contact_exp h,Real.exp_le_exp]
  linarith

include p in
theorem start_price :
    price s i₀ j₀ * (b₀).S ≤ 2*q.setup.M*q.setup.loss.K*A := by
  have hp := q.setup.nonneg
  have hs := s.grid.pos i₀
  have ht : (b₀).S ≤ 2*s.grid.t i₀ :=
    (s.grid.onArc r.bound r.arc).after.trans
      (mul_le_mul_of_nonneg_right (by linarith only [q.setup.small]) hs.le)
  refine (mul_le_mul (price_le s i₀ j₀ p.bound) ht (b₀).positive.le (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (show (2*q.setup.M)*s.grid.k ≤ _ by
    rw [mul_assoc (2*q.setup.M)]
    exact mul_le_mul_of_nonneg_left s.grid.count (by positivity))
  field_simp
  ring

def allowanceAt (A : ℝ) := Real.exp (A/1000)
def prior (A : ℝ) := Real.exp (-A/5)
def laterBudget (A : ℝ) := Real.exp (-A/8)

theorem transfer_scale (A : ℝ) : allowanceAt A ^75 * prior A = laterBudget A := by
  rw [allowanceAt,prior,laterBudget,← Real.exp_nat_mul,← Real.exp_add]
  push_cast
  ring_nf

theorem transfer_domain (hx : -A/100 ≤ x) : 1/(b₀).S ≤ allowanceAt A ^20 := by
  rw [r.contact_exp h,one_div,← Real.exp_neg,allowanceAt,← Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  linarith only [hx]

theorem late_discount (X : ℝ) :
    ∀ᶠ A : ℝ in atTop, leak ⌊A⌋₊ * Real.exp (X*A) ≤ prior A ∧ leak ⌊A⌋₊ ≤ 1 := by
  filter_upwards [eventually_ge_atTop (40000:ℝ),
    eventually_ge_atTop (12800*(X+2))] with a ha hx
  have hc : a/2 ≤ (⌊a⌋₊:ℝ) := by linarith only [ha,Nat.lt_floor_add_one a]
  have hl : 4 ≤ Real.exp a := by linarith only [Real.add_one_le_exp a,ha]
  have hk : (a/2)^2 ≤ (⌊a⌋₊:ℝ)^2 := pow_le_pow_left₀ (by linarith only [ha]) hc _
  have hn : 0 ≤ a := by linarith only [ha]
  have hu := mul_le_mul_of_nonneg_right hl (Real.exp_pos (-(⌊a⌋₊:ℝ)^2/3200)).le
  rw [← Real.exp_add] at hu
  constructor
  · refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans ?_
    rw [prior,← Real.exp_add,Real.exp_le_exp]
    linarith only [hk,hn,mul_le_mul_of_nonneg_right hx hn]
  · refine hu.trans (Real.exp_le_one_iff.mpr ?_)
    linarith only [hk,hn,mul_le_mul_of_nonneg_right ha hn]

theorem fixed_allowance (X : ℝ) : ∀ᶠ A in atTop, X*A ≤ allowanceAt A := by
  filter_upwards [eventually_ge_atTop (4000000*X),eventually_ge_atTop (0:ℝ)] with a hx ha
  have hh : a/2000 ≤ Real.exp (a/2000) := by linarith only [Real.add_one_le_exp (a/2000)]
  refine le_trans (le_of_eq ?_) (show a*X ≤ allowanceAt a from ?_)
  · ring
  rw [allowanceAt,show a/1000 = a/2000+a/2000 by ring,Real.exp_add]
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hx ha])
    (mul_self_le_mul_self (by positivity) hh)

end Gauge.Shot
end Critical.Shield.Method.Vary
