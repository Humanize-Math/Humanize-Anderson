import Critical.TransitSparsePure

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseTariffInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Sparse
open Room

def ratio (A : ℝ) := allowanceAt (5*A/4)

theorem scalar_setup (q : Plan β) :
    ∀ᶠ A in atTop, Threshold q 0 (5*A/4) ∧ 900 ≤ A := by
  have h : Tendsto (fun A : ℝ => 5*A/4) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 5)).atTop_div_const (by norm_num)
  exact (h.eventually (threshold q 0)).and (eventually_ge_atTop _)

theorem smooth_budget (ha : Threshold q 0 (5*A/4)) (ha' : 900 ≤ A)
    (hx : -A/88 ≤ x) (hx' : x ≤ -A/90) (hy : -A/100 ≤ y) (hy' : y ≤ 0) :
    let C := ratio A/(a₀).S
    Tariff (a₀) (b₀) 0 0 C (ratio A) ∧ (b₀).S/16 < (a₀).S/16 ∧
      ∀ ht : (b₀).S/16 < (a₀).S/16, ∀ u : UnitTorus,
      ‖physicalHeatVector (L := 1) (sub_pos.mpr ht) u‖ ≤ C := by
  intro C
  have hh : 2*(b₀).S ≤ (a₀).S := by
    rw [r.contact_exp h,p.contact_exp h]
    refine (mul_le_mul_of_nonneg_right
      (show 2 ≤ Real.exp 1 by linarith only [Real.add_one_le_exp 1]) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [hx',hy,ha']
  have hu : (a₀).S ≤ 1 := by rw [p.contact_exp h,Real.exp_le_one_iff];linarith
  have hs := (a₀).positive
  have hb := (b₀).positive
  have h₀ : 0 ≤ ratio A := by unfold ratio allowanceAt; positivity
  refine ⟨⟨ha.lower,by linarith,hu,by simpa using h₀,le_rfl,zero_le_one,le_rfl,
    (div_mul_cancel₀ _ hs.ne').le,div_nonneg h₀ hs.le,ha.gap,?_⟩,
    by linarith,?_⟩
  · rw [r.contact_exp h,one_div,← Real.exp_neg,ratio,allowanceAt,←Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith only [hx,s.pos]
  intro ht u
  refine (ha.vector (sub_pos.mpr ht) (by linarith) u).trans ?_
  refine (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity : 0 < (a₀).S/32)
    (by linarith only [hh] : (a₀).S/32 ≤ (a₀).S/16 - (b₀).S/16))
      (div_nonneg h₀ (by norm_num))).trans_eq ?_
  unfold C ratio
  ring

theorem first_charge {D : ℝ} (hd : 0 ≤ D)
    (ht : Tariff (a₀) (b₀) 0 0 (ratio A/(a₀).S) (ratio A)) :
    coefficient (a₀) (b₀) (ratio A/(a₀).S) * (D/(b₀).S^3) ≤
      (Real.exp (A/8)*D + Real.exp (-A/7))/Real.exp (2*y)^3 := by
  rw [coefficient,div_mul_eq_mul_div,←p.contact_exp h]
  refine div_le_div_of_nonneg_right ((ht.first_bill hd).trans ?_) (by have := (a₀).positive; positivity)
  have he : (ratio A)^75 ≤ Real.exp (A/8) := by
    rw [ratio,allowanceAt,← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith only [s.pos]
  linarith only [mul_le_mul_of_nonneg_right he hd,mul_nonneg (Real.exp_pos (A/8)).le hd,
    Real.exp_pos (-A/7)]

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
