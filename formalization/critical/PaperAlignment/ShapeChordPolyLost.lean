import Critical.OriginTouchReceipt

/-! Multiplying either lost insertion by a unit-bounded scalar does
not increase its centered square or its weighted absolute mean. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Residual.Touch
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 420000
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open Born Shield.Alarm ProbabilityTheory
open Critical.Shield.Method.Vary.Gauge.Shot
local instance chordPolyLostOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
open Trajectory (centeredRead)
open Tangent.Origin
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {X Y Z : Ω → ℂ} {s A B a : ℝ}
local notation "μ" => (P : Measure Ω)

theorem Receipt.contract (h : Receipt P s A X) (ha : |a| ≤ 1) (hs : 0 ≤ s) :
    Receipt P s A (fun z => (a:ℂ)*X z) := by
  have he (z) : ‖centeredRead P (fun z => (a:ℂ)*X z) z‖^2 =
      |a|^2 * ‖centeredRead P X z‖^2 := by
    rw [centeredRead,centeredRead,integral_const_mul,← mul_sub,norm_mul,Complex.norm_real,
        Real.norm_eq_abs,mul_pow]
  refine ⟨h.int.const_mul _,⟨h.centered.pos,?_,?_⟩,?_⟩
  · simp_rw [he]
    exact h.centered.int.const_mul _
  · simp_rw [he]
    rw [integral_const_mul]
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) ha)).trans h.centered.bound
  · simp_rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) ha) hs).trans h.first

theorem Receipt.lost (h : Receipt P s A X) (k : Receipt P s A Y)
    (l : Receipt P s B Z) (ha : |a| ≤ 1) (hs : 0 ≤ s) (hB : B ≤ 2*A) :
    Receipt P s (10*A) (fun z => Z z + X z + (a:ℂ)*Y z) := by
  have hh := h.contract (show |(-1:ℝ)| ≤ 1 by norm_num) hs
  have hk := k.contract (show |-a| ≤ 1 by rwa [abs_neg]) hs
  refine (((l.less hh hs).less hk hs).weaken
    (by linarith only [h.centered.pos,hB])).same ?_
  exact .of_forall fun z => by simp only [Complex.ofReal_neg,Complex.ofReal_one];ring

end Critical.Trajectory.FirstContact.Outer.Residual.Touch
end