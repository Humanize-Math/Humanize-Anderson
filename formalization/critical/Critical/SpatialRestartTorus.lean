import Critical.SpatialRestartPacking
import Critical.SpatialRestartTaper

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Set
open scoped FixedMass
local instance spatialRestartTorusFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus

variable {r κ R : ℝ} (x : UnitTorus)

def probeWindow (R : ℝ) := Metric.ball x R ×ˢ Metric.ball x R
def taperLeg (r κ : ℝ) : C(UnitTorus,ℝ) :=
  ⟨fun y => -(κ/r)*(2*dist y x/3),by fun_prop⟩
def probeFee (r κ : ℝ) (p : PT) :=
  Real.exp (taperLeg x r κ p.1)^2 * Real.exp (taperLeg x r κ p.2)^2

theorem probeWindow_meas : MeasurableSet (probeWindow x R) :=
  measurableSet_ball.prod measurableSet_ball

theorem probeWindow_mass (hR : 0 < R) :
    Real.sqrt (((ν₂).restrict (probeWindow x R)).real univ) ≤ (2*R)^4 := by
  let V := (μ₀).real (Metric.ball x R)
  have he : ((ν₂).restrict (probeWindow x R)).real univ = V^2 := by
    unfold V Measure.real probeWindow
    rw [Measure.restrict_apply_univ,Measure.prod_prod, ENNReal.toReal_mul, sq]
  rw [he,Real.sqrt_sq (show 0 ≤ V from measureReal_nonneg)]
  exact Seed.ball_upper _ hR

theorem taperLeg_upper (hr : 0 < r) (hk : 0 < κ) (y : UnitTorus) :
    Real.exp (taperLeg x r κ y)^2 ≤ 1 := by
  refine pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr ?_)
  change -(κ/r)*(2*dist y x/3) ≤ 0
  rw [neg_mul]
  exact neg_nonpos.mpr (by positivity)

theorem probeFee_upper (hr : 0 < r) (hk : 0 < κ) (p : PT) :
    probeFee x r κ p ≤ 1 :=
  (mul_le_of_le_one_left (sq_nonneg _) (taperLeg_upper x hr hk p.1)).trans
    (taperLeg_upper x hr hk p.2)

theorem taperLeg_tail (hr : 0 < r) (hk : 0 < κ) (y : UnitTorus)
    (hy : y ∉ Metric.ball x (R*r)) :
    Real.exp (taperLeg x r κ y)^2 ≤ Real.exp (-(2*κ/3)*R)^2 := by
  have hh : R*r ≤ dist y x := le_of_not_gt hy
  refine pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_) 2
  change -(κ/r)*(2*dist y x/3) ≤ -(2*κ/3)*R
  calc
    _ ≤ -(κ/r)*(2*(R*r)/3) := by
      rw [neg_mul,neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = _ := by field_simp; ring

theorem probeFee_tail (hr : 0 < r) (hk : 0 < κ) (p : PT)
    (hp : p ∉ probeWindow x (R*r)) :
    probeFee x r κ p ≤ Real.exp (-(2*κ/3)*R)^2 := by
  by_cases h : p.1 ∈ Metric.ball x (R*r)
  · refine (mul_le_of_le_one_left (sq_nonneg _) (taperLeg_upper x hr hk p.1)).trans
      (taperLeg_tail x hr hk p.2 (fun hu => hp ⟨h,hu⟩))
  exact (mul_le_of_le_one_right (sq_nonneg _) (taperLeg_upper x hr hk p.2)).trans
    (taperLeg_tail x hr hk p.1 h)

/-- Moving the center of the spatial weight by one localization radius
has cost independent of the scales. -/
theorem taperLeg_center (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ)
    {p : UnitTorus} (hp : dist p x ≤ r) (y : UnitTorus) :
    -(taperLeg x r κ y) ≤ κ + screeningDistanceWeight p r κ y := by
  refine le_trans ?_ (add_le_add le_rfl (screeningDistanceWeight_bounds p y hr hu hk.le).1)
  have hh := (dist_triangle y p x).trans (add_le_add le_rfl hp)
  change -(-(κ/r)*(2*dist y x/3)) ≤ _
  rw [neg_mul,neg_neg]
  calc
    _ ≤ κ/r*(2*(dist y p+r)/3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2*κ/3 + κ/r*(2*dist y p/3) := by field_simp; ring
    _ ≤ _ := add_le_add (by linarith) le_rfl

end Critical.Shield.Method.Vary.Gauge.Board
