import Critical.TransitSparseTariff
import Critical.TransitFilteredScale

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "C₀" => (ratio A/Contact.S (a₀))

/-- Charged norm and truncation loss for any suffix. -/
theorem suffix_price (ha : Threshold q 0 (5*A/4)) (ha' : 40000 ≤ A)
    (hx : -A/88 ≤ x) (hx' : x ≤ -A/90) (hy : -A/100 ≤ y) (hy' : y ≤ 0)
    {k : ℕ} (hk : i₀ ≤ k) :
    prepSize (a₀) (b₀) (price s k j₀) (C₀) ≤ ceiling A ∧
    leak n₀ * price s k j₀ * columnSize (a₀) (C₀) ≤ leakage n₀ := by
  obtain ⟨ht,_⟩ := smooth_budget p r h ha (by linarith) hx hx' hy hy'
  have h₀ : A-1 ≤ n₀ := by linarith only [Nat.lt_floor_add_one A]
  have h₁ : 4*Real.exp (-(n₀^2)/3200)*ceiling A ≤ leakage n₀ := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show 4 ≤ Real.exp A by
        linarith only [ha',Real.add_one_le_exp A]) (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
    unfold leakage
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    have hn := pow_le_pow_left₀ (show 0 ≤ A-1 by linarith only [ha']) h₀ 2
    nlinarith only [hn,ha']
  have h₂ : leak n₀ ≤ 1 :=
    (le_mul_of_one_le_right (by unfold leak; positivity) (ceiling_large s.pos.le)).trans
      (h₁.trans leakage_small)
  have he : price s k j₀ ≤ price s i₀ j₀ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hk le_rfl)
      (fun l _ _ => div_nonneg q.setup.nonneg (s.grid.pos _).le)
  have hh : Tariff (a₀) (b₀) (price s k j₀) (leak n₀) (C₀) (ratio A) := by
    refine ⟨ht.lower,ht.ordered,ht.top,?_,price_nonneg _ _ _,h₂,
      by unfold leak; positivity,ht.vector,ht.large,ht.gap,ht.scales⟩
    refine (mul_le_mul_of_nonneg_right he (b₀).positive.le).trans
      ((p.start_price r h).trans (le_trans ?_ ha.amp))
    exact mul_le_mul_of_nonneg_left (by linarith only [s.pos])
      (by have := q.setup.nonneg; have := q.setup.loss.pos; positivity)
  have hg : (ratio A)^4 ≤ ceiling A*(b₀).S := by
    rw [r.contact_exp h,ceiling,ratio,allowanceAt,←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
    push_cast
    linarith only [hx,s.pos]
  refine ⟨le_of_mul_le_mul_right (hh.prep.trans hg) (b₀).positive,
    le_of_mul_le_mul_right (hh.residue.trans ?_) (b₀).positive⟩
  have hn := pow_le_pow_right₀ (show 1 ≤ ratio A by linarith only [ht.lower]) (by decide : 3 ≤ 4)
  refine (mul_le_mul_of_nonneg_left (hn.trans hg) hh.leak).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right h₁ (b₀).positive.le

theorem suffix_vector (ha : Threshold q 0 (5*A/4)) (hx : -A/88 ≤ x)
    {t : ℝ} (ht : 0 < t) (h₁ : t ≤ 1) (h₂ : (b₀).S/16 ≤ t) (u : UnitTorus) :
    ‖physicalHeatVector (L := 1) ht u‖ ≤ ceiling A := by
  refine (ha.vector ht h₁ u).trans ((mul_le_mul_of_nonneg_left
    (inv_anti₀ (by have := (b₀).positive; positivity) h₂)
    (by have := ha.lower; linarith)).trans ?_)
  rw [r.contact_exp h,inv_div,←mul_div_assoc]
  refine le_trans (le_of_eq ?_) (show ratio A/Real.exp (2*x)/2 ≤ ceiling A from ?_)
  · unfold ratio; ring
  · refine (half_le_self (by unfold ratio allowanceAt;positivity)).trans ?_
    rw [ratio,allowanceAt,ceiling,← Real.exp_sub,Real.exp_le_exp]
    linarith only [hx,s.pos]

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
