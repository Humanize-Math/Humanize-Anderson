import Critical.TransitFilteredCells

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFineTimeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem Prefilter.earlier {f : UnitTorusL2} {τ σ M E : ℝ} {hs : 0 < σ}
    (hu : Prefilter hs M E f) (ht : 0 < τ) (h₁ : τ ≤ σ) : Prefilter ht M E f := by
  obtain ⟨u,hM,hE⟩ := hu
  obtain ⟨v,hv,he⟩ := heat_prefilter ht hs h₁ u
  have he := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))
  exact ⟨v,hv.trans hM,by rwa [← he]⟩

namespace Sparse

/-- This heat time is below the smoothing time of every insertion after the cut. -/
def fineTime (A x : ℝ) := Real.exp (2*x)/16/(⌊A⌋₊:ℝ)^2

theorem fineTime_pos (s : Gauge W φ m B A) (x : ℝ) : 0 < fineTime A x :=
  div_pos (by positivity) (sq_pos_of_pos s.rolling_good.2.1.1)

theorem fineTime_le (ha : 40000 ≤ A) : fineTime A x ≤ (b₀).S/16 := by
  rw [r.contact_exp h]
  have hi : 2 ≤ (⌊A⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one A,ha]
  exact div_le_self (by positivity) (by nlinarith only [hi])

include r h in
theorem fineTime_start : 2*fineTime A x ≤ s.grid.t (i₀)/(⌊A⌋₊:ℝ)^2 := by
  have ht := s.grid.pos (i₀)
  have he : (b₀).S ≤ 2*s.grid.t (i₀) :=
    (s.grid.onArc r.bound r.arc).after.trans
      (mul_le_mul_of_nonneg_right (by linarith only [q.setup.small]) ht.le)
  rw [fineTime,← r.contact_exp h,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [he,ht]) (sq_nonneg _)

include r h in
theorem fineTime_later {l : ℕ} (hl : i₀ ≤ l) (hk : l < s.grid.k) :
    2*fineTime A x ≤ s.grid.t (l+1)/(⌊A⌋₊:ℝ)^2 :=
  (fineTime_start r h).trans (div_le_div_of_nonneg_right
    (s.grid.increasing (hl.trans (Nat.le_succ l)) hk) (sq_nonneg _))

private theorem scale_floor (ha : 4000000 ≤ A) : (⌊A⌋₊:ℝ) ≤ Real.exp (A/1000) := by
  have hh : A ≤ (A/2000)^2 := by nlinarith only [ha]
  rw [show A/1000 = A/2000 + A/2000 by ring,Real.exp_add,← sq]
  exact (Nat.floor_le (by linarith only [ha])).trans (hh.trans
    (pow_le_pow_left₀ (by linarith only [ha]) (by linarith only [Real.add_one_le_exp (A/2000)]) 2))

include s in
theorem fine_vector (ha : Threshold q 0 (5*A/4)) (ha' : 4000000 ≤ A) (hx : -A/88 ≤ x)
    {t : ℝ} (ht : 0 < t) (h₁ : t ≤ 1) (h₂ : fineTime A x ≤ t) (u : UnitTorus) :
    ‖physicalHeatVector (L := 1) ht u‖ ≤ ceiling A := by
  refine (ha.vector ht h₁ u).trans ((mul_le_mul_of_nonneg_left
    (inv_anti₀ (fineTime_pos s x) h₂) (by have := ha.lower; linarith)).trans ?_)
  rw [fineTime,inv_div]
  refine le_trans (le_of_eq ?_) (show ratio A*(⌊A⌋₊:ℝ)^2/Real.exp (2*x)/2 ≤ ceiling A from ?_)
  · unfold ratio; ring
  refine (half_le_self (by unfold ratio allowanceAt;positivity)).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) (scale_floor ha') 2) (by unfold ratio allowanceAt;positivity))
    (Real.exp_pos _).le).trans ?_
  rw [ratio,allowanceAt,ceiling,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_sub,Real.exp_le_exp]
  push_cast
  linarith only [hx,s.pos]

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
