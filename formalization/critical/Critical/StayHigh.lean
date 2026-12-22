import Critical.StayRows

/-! A pointwise moment of order 58 pays for the exceptional part of
the row. The weight only has a mass bound, uniformly in the cutoff.
Finiteness at a single cutoff is used for interchanging integrals. -/
noncomputable section
namespace Critical.Stay.Source.Kernel
open PAM4D FixedMass MeasureTheory
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω} {d : Modes.Sample Ω}
  {S g M K : ℝ} {k : Grid 4} {b : Source Q d S} (h : Kernel b g)
local notation "μ" => (Q : Measure Ω)
local notation "ν" => (volume : Measure UnitTorus)


private theorem finite {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m]
    {F : X → ℝ} {C : ℝ} (hm : Measurable F) (hb : ∀ x, |F x| ≤ C) :
    Integrable F m :=
  (integrable_const C).mono' hm.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hb x)

private theorem row_ineq {r v : UnitTorus → ℝ}
    (hr : Integrable r) (hv : Integrable (fun y => r y*v y))
    (hv₂ : Integrable (fun y => r y*(v y)^2))
    (hn : ∀ y, 0 ≤ r y) (hu : ∫ y, r y ≤ 1) :
    (∫ y, r y*v y)^2 ≤ ∫ y, r y*(v y)^2 := by
  let t := ∫ y, r y*v y
  have hh (y) : 2*t*(r y*v y) ≤ t^2*r y + r y*(v y)^2 := by
    linarith only [mul_nonneg (hn y) (sq_nonneg (t-v y))]
  have hi := integral_mono (hv.const_mul (2*t)) ((hr.const_mul (t^2)).add hv₂) hh
  rw [integral_const_mul,integral_add' (hr.const_mul (t^2)) hv₂,integral_const_mul] at hi
  change t^2 ≤ _
  change 2*t*t ≤ _ at hi
  linarith only [hi,mul_le_of_le_one_right (sq_nonneg t) hu]

def weight (z y : UnitTorus) := |h.ρ z y|

def square (x : Ω) (z y : UnitTorus) :=
  h.weight z y * ‖h.u x z y‖^58

theorem weight_meas (z : UnitTorus) : Measurable (h.weight z) :=
  (h.meas_ρ.comp (show Measurable (fun y : UnitTorus => (z,y)) from
    measurable_const.prodMk measurable_id)).abs

theorem weight_int (z : UnitTorus) : Integrable (h.weight z) :=
  finite (C := h.B) (h.weight_meas z) (fun y => by rw [weight,abs_abs]; exact h.rho_bounded z y)

theorem square_cap (x : Ω) (z y : UnitTorus) : |h.square x z y| ≤ h.B*h.B^58 := by
  have hb := h.nonneg
  rw [square,weight,abs_of_nonneg (by positivity)]
  exact mul_le_mul (h.rho_bounded z y) (pow_le_pow_left₀ (norm_nonneg _) (h.u_bounded x z y) _)
    (by positivity) hb

theorem square_meas : Measurable (fun p : Ω × UnitTorus × UnitTorus =>
    h.square p.1 p.2.1 p.2.2) :=
  (h.meas_ρ.comp (show Measurable (fun p : Ω × UnitTorus × UnitTorus => p.2)
    from measurable_snd)).abs.mul (h.meas_u.norm.pow_const 58)

theorem square_int (x : Ω) (z : UnitTorus) : Integrable (h.square x z) :=
  finite (C := h.B*h.B^58) (h.square_meas.comp
    (show Measurable (fun y : UnitTorus => (x,z,y)) from
    measurable_const.prodMk (measurable_const.prodMk measurable_id))) (h.square_cap x z)

theorem row_bound (hm : 0 ≤ M) (hg : 0 < g) (x : Ω) (z : UnitTorus) :
    (highRows M g h.ρ (h.high x) z)^2 ≤ (M*g)^2 * ∫ y, h.square x z y := by
  let v (y) := M*g * ‖h.u x z y‖^29
  have hv : Integrable (fun y => h.weight z y * v y) := by
    have hu : Measurable (fun y => h.u x z y) :=
      h.meas_u.comp (show Measurable (fun y : UnitTorus => (x,z,y)) from
        measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hb := h.nonneg
    refine finite (C := h.B*(M*g*h.B^29)) ((h.weight_meas z).mul
      ((show Measurable (fun _ : UnitTorus => M*g) from measurable_const).mul
        (hu.norm.pow_const 29))) (fun y => ?_)
    unfold weight v
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul (h.rho_bounded z y) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (h.u_bounded x z y) _) (by positivity))
      (by positivity) hb
  have he (y) : h.weight z y * (v y)^2 = (M*g)^2*h.square x z y := by
    unfold v square
    ring
  have hv₂ : Integrable (fun y => h.weight z y * (v y)^2) := by
    simp_rw [he]
    exact (h.square_int x z).const_mul _
  have hu := row_ineq (h.weight_int z) hv hv₂ (fun _ => abs_nonneg _) (h.rows z)
  simp_rw [he,integral_const_mul] at hu
  refine le_trans (pow_le_pow_left₀ ?_ (integral_mono (h.row M x z) hv ?_) 2) hu
  · exact integral_nonneg (fun _ => by unfold highMoment; positivity)
  · intro y
    unfold highMoment weight v
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (h.high_le x z y) _) (by positivity :
        0 ≤ M*|h.ρ z y| * g)).trans_eq (by ring)

theorem slice (x : Ω) : Integrable (fun p : UnitTorus × UnitTorus => h.square x p.1 p.2)
    ((ν).prod ν) :=
  finite (C := h.B*h.B^58) (h.square_meas.comp (show
    Measurable (fun p : UnitTorus × UnitTorus => (x,p)) from
    measurable_const.prodMk measurable_id))
    (fun p => h.square_cap x p.1 p.2)

theorem slice_bound {D : ℝ} (hd : ∀ z y, (∫ x, ‖h.u x z y‖^58 ∂μ) ≤ D) :
    (∫ q : UnitTorus × UnitTorus, ∫ x, h.square x q.1 q.2 ∂μ ∂(ν).prod ν) ≤ D := by
  let F (z y : UnitTorus) := ∫ x, h.square x z y ∂μ
  have hh : Integrable (fun p : Ω × UnitTorus × UnitTorus => h.square p.1 p.2.1 p.2.2)
      ((μ).prod ((ν).prod ν)) :=
    finite (C := h.B*h.B^58) h.square_meas (fun p => h.square_cap _ _ _)
  have hi : Integrable (Function.uncurry F) ((ν).prod ν) := hh.integral_prod_right
  change (∫ q, Function.uncurry F q ∂(ν).prod ν) ≤ D
  rw [integral_prod _ hi]
  refine (integral_mono_ae hi.integral_prod_left (integrable_const D) ?_).trans_eq
    (by simp)
  filter_upwards [hi.prod_right_ae] with z hz
  have hn : 0 ≤ D := (integral_nonneg (fun _ => by positivity)).trans (hd z z)
  refine (integral_mono hz ((h.weight_int z).mul_const D) ?_).trans ?_
  · intro y
    change (∫ x, h.weight z y * ‖h.u x z y‖^58 ∂μ) ≤ _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hd z y) (abs_nonneg _)
  · rw [integral_mul_const]
    exact mul_le_of_le_one_left hn (h.rows z)

theorem moment {D : ℝ} (hm : 0 ≤ M) (hg : 0 < g)
    (hd : ∀ z y, (∫ x, ‖h.u x z y‖^58 ∂μ) ≤ D) :
    (∫ x, highMass M g h.ρ (h.high x) ∂μ) ≤ (M*g)^2*D := by
  let F (x : Ω) (q : UnitTorus × UnitTorus) := h.square x q.1 q.2
  have hi : Integrable (Function.uncurry F) ((μ).prod ((ν).prod ν)) :=
    finite (C := h.B*h.B^58) h.square_meas (fun p => h.square_cap _ _ _)
  refine (integral_mono (h.mass M) (hi.integral_prod_left.const_mul ((M*g)^2)) ?_).trans ?_
  · intro x
    have hu : Integrable (Function.uncurry (h.square x)) ((ν).prod ν) := h.slice x
    change _ ≤ (M*g)^2 * ∫ q, Function.uncurry (h.square x) q ∂(ν).prod ν
    rw [integral_prod _ hu,← integral_const_mul]
    exact integral_mono (h.rows_int M x) (hu.integral_prod_left.const_mul _)
      (h.row_bound hm hg x)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((integral_integral_swap hi).trans_le
      (h.slice_bound hd)) (sq_nonneg _)

end Critical.Stay.Source.Kernel
