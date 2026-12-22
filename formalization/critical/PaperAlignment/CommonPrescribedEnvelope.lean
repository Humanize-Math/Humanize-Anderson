import PaperAlignment.CommonPrescribedAllowance
import PaperAlignment.CommonPrescribedTrial

/-! A choice of the exponent for cellwise exclusions that is
independent of the mollifier radius, reference, velocity and test. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedEnvelopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P
open Method

def expense (m : Method q.setup) (J : ℝ) :=
  60 + 2 * |Gauge.historyExponent m| + |J|

theorem expense_pos (m : Method q.setup) (J : ℝ) : 0 < expense m J := by
  unfold expense
  positivity

theorem uniform_price (m : Method q.setup) (E J : ℝ) (d : ℕ) :
    ∀ᶠ n in atTop, ∀ {s w : ℝ}, 0 ≤ s → s ≤ n/100 → 0 ≤ w → w ≤ Real.exp (J*n) →
    ∀ {a : Gauge W φ m B n} {x v : State},
    speed x v ≤ Real.exp (4*n) →
    Exposure.allowance s (10*q.setup.δ) ((n^d)⁻¹) (q.setup.potential/a.startTime)
      E (physicalCharge m n x v) w v ≤ Real.exp (expense m J*n) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(d*2):ℝ)
    1 zero_lt_one).const_mul (E^2)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    Gauge.account W φ m B,eventually_ge_atTop (256:ℝ),
    eventually_ge_atTop ((10*q.setup.δ)⁻¹)] with n he hp hn hd
  intro s w hs hs' hw hw' a x v hv
  let X := Real.exp n
  let Y := Real.exp (|Gauge.historyExponent m| * n)
  let Z := Real.exp (|J| * n)
  have hn' : 0 < n := by linarith only [hn]
  have hx : n ≤ X := by unfold X; linarith only [Real.add_one_le_exp n]
  have hy : 1 ≤ Y := Real.one_le_exp_iff.mpr (by positivity)
  have hz : 1 ≤ Z := Real.one_le_exp_iff.mpr (by positivity)
  have ht : time s ≤ 1 := by
    rw [time]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
  have ht' : 4/time s ≤ X^2 := by
    rw [time,Real.exp_neg,inv_pow,div_inv_eq_mul,← Real.exp_nat_mul]
    have h₄ : (4:ℝ) ≤ X := (by norm_num : (4:ℝ) ≤ 256).trans (hn.trans hx)
    have hg : Real.exp ((2:ℕ)*s) ≤ X := by
      apply Real.exp_le_exp.mpr
      norm_num
      linarith only [hs',hn]
    exact (mul_le_mul h₄ hg (Real.exp_pos _).le (Real.exp_pos n).le).trans_eq (sq X).symm
  have hb : q.setup.potential/a.startTime ≤ X^8 := by
    refine (hp a).spread.trans_eq ?_
    unfold X
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
    norm_num
    ring_nf
  have he' : E^2*(((n^d)⁻¹)⁻¹)^2 ≤ X := by
    rw [Real.rpow_natCast,pow_mul,neg_mul,one_mul,Real.exp_neg,← div_eq_mul_inv,
      ← mul_div_assoc,div_le_iff₀ (Real.exp_pos _),one_mul] at he
    rwa [inv_inv]
  have hv' : speed x v ≤ X^4 := by
    unfold X
    rw [← Real.exp_nat_mul]
    norm_num
    exact hv
  have hu : ‖kinetic v‖ ≤ X^4 :=
    le_trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) hv'
  have ha : physicalCharge m n x v ≤ Y^2 * X^36 := by
    have hu : Real.exp (Gauge.historyExponent m*n) ≤ Y :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self _) hn'.le)
    have hq : Real.exp (2*n) = X^2 := by unfold X; rw [sq,← Real.exp_add,two_mul]
    unfold physicalCharge
    rw [hq]
    refine le_trans ?_ (show Y^2 * (X^2)^14 * (X^4)^2 = Y^2 * X^36 by ring).le
    have hv₀ := speed_pos x v
    gcongr
  have hz' : w ≤ Z := hw'.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_abs_self _) hn'.le))
  refine (Exposure.allowance_bound (hn.trans hx) hy hz ht ht'
    (mul_pos (by norm_num) q.setup.pos) (hd.trans hx) (div_nonneg q.setup.bound a.startTime_pos.le)
    hb he' hu (by unfold physicalCharge; positivity) ha hw hz').trans_eq ?_
  unfold X Y Z expense
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
  congr 1
  norm_num
  ring

#print axioms uniform_price
end Critical.Shield.Prescribed
