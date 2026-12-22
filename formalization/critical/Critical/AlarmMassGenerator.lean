import Critical.AlarmMassPotential
import Critical.AlarmMassMoment
import Critical.AlarmResponse

/-! The two real constant-mode paths, with the second obtained from
the differential equation for the first. Bounds in this file are
local to a cutoff and need not be uniform in the mesh. -/
noncomputable section
namespace Critical.Shield.Alarm.Visit.Retained
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set Mass
open scoped FixedMass InnerProductSpace Topology

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 850000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) {j : ℕ}

theorem measurable_field (h : Regular v.p) (hj : j ≤ r.k)
    {x : ℝ} (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (u : UnitTorusL2) :
    Measurable (fun z => r.field j x z u) := by
  let d := v.p.pre j
  let g (z : Z) := Classical.choice (r.exists_field h hj hx z)
  let R (z : Z) := (g z).R
  have hr : Measurable R := d.inverse_measurable (Screen.corr v.p.a (radiusTime x))
    (fun z => (g z).eqn)
  have he (z : Z) : r.field j x z = -d.V z + d.V z*R z*d.V z := by
    have hi := r.field_eq j x z
    rw [min_eq_left hj] at hi
    exact hi (g z)
  simp_rw [he]
  have hm := measurable_operator_apply_random R
    (fun y => hr.apply_continuousLinearMap y) (d.meas u)
  exact (d.meas u).neg.add (measurable_operator_apply_random d.V d.meas hm)

theorem measurable_velocity (h : Regular v.p) (hj : j ≤ r.k)
    {x : ℝ} (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (u : UnitTorusL2) :
    Measurable (fun z => r.velocity j x z u) := by
  have hm := r.measurable_field h hj hx
  exact measurable_operator_apply_random _ hm
    ((connector v.p.a x).measurable.comp (hm u))

def fieldCost (B t δ : ℝ) := B + B*(t/(10*δ))*B

theorem upper_time {x : ℝ} (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    radiusTime x ≤ radiusTime (r.logRadius (j+1)) :=
  pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hx.2) _

theorem bound_field (h : Regular v.p) (hj : j ≤ r.k)
    {B : ℝ} (hb : 0 ≤ B) (hu : ∀ z, ‖(v.p.pre j).V z‖ ≤ B)
    {x : ℝ} (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (z : Z) :
    ‖r.field j x z‖ ≤ fieldCost B (radiusTime (r.logRadius (j+1))) s.δ := by
  let d := v.p.pre j
  let a := Classical.choice (r.exists_field h hj hx z)
  let p : Medium v.p.a d.ref (radiusTime x) (10*s.δ) := ⟨d.V z,d.symm z,a⟩
  have he : r.field j x z = -p.U + p.U*p.step.R*p.U := by
    have hi := r.field_eq j x z
    rw [min_eq_left hj] at hi
    exact hi a
  have hd := mul_pos (by norm_num : (0:ℝ) < 10) s.pos
  have hr := (p.R_norm hd).trans (div_le_div_of_nonneg_right (r.upper_time hx) hd.le)
  have hh : ‖p.U‖ ≤ B := hu z
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add (by rw [norm_neg]; exact hh)
    ((norm_mul_le _ _).trans ?_))
  exact mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hh hr (norm_nonneg _) hb)) hh
    (norm_nonneg _) (mul_nonneg hb (div_nonneg (pos _).le hd.le))

def observe : UnitTorusOperator →L[ℝ] ℝ :=
  let e := torusOperatorMode 1 (0 : Grid 4)
  Complex.reCLM.comp (((innerSL ℂ e).comp (ContinuousLinearMap.apply ℂ UnitTorusL2 e)).restrictScalars ℝ)

def X (j : ℕ) (t : ℝ) := Kernel.constant (r.field j t)
def Y (j : ℕ) (t : ℝ) := Kernel.constant (r.velocity j t)

private theorem measurable_constant {T : Z → UnitTorusOperator}
    (hm : ∀ u, Measurable (fun z => T z u)) :
    Measurable (Kernel.constant T) := by
  let e := torusOperatorMode 1 (0 : Grid 4)
  exact Complex.continuous_re.measurable.comp ((innerSL ℂ e).measurable.comp (hm e))

variable (h : Regular v.p) (hj : j ≤ r.k) (hd : (v.p.pre j).ref.D = v.p.a.D)
    {B : ℝ}

private theorem cost_nonneg (t : ℝ) (ht : 0 < t) (hδ : 0 < s.δ) (hb' : 0 ≤ B) :
    0 ≤ fieldCost B t s.δ := by unfold fieldCost; positivity

def xMoment (h : Regular v.p) (hj : j ≤ r.k) (hd : (v.p.pre j).ref.D = v.p.a.D)
    {B : ℝ} (hb : 0 ≤ B) (hu : ∀ z, ‖(v.p.pre j).V z‖ ≤ B) :
    Moment (r.logRadius j) (r.logRadius (j+1)) (r.X j) where
  bound := ‖observe‖ * fieldCost B (radiusTime (r.logRadius (j+1))) s.δ
  nonneg := mul_nonneg (norm_nonneg observe) (cost_nonneg _ (pos (r.logRadius (j+1))) s.pos hb)
  size t ht z := by
    rw [← Real.norm_eq_abs]
    exact (observe.le_opNorm (r.field j t z)).trans (mul_le_mul_of_nonneg_left
      (r.bound_field h hj hb hu ht z) (norm_nonneg observe))
  meas _ ht := measurable_constant (r.measurable_field h hj ht)
  cont z := observe.continuous.comp_continuousOn (r.field_cont h hj hd z)

def yMoment (h : Regular v.p) (hj : j ≤ r.k) (hd : (v.p.pre j).ref.D = v.p.a.D)
    {B : ℝ} (hb : 0 ≤ B) (hu : ∀ z, ‖(v.p.pre j).V z‖ ≤ B) :
    Moment (r.logRadius j) (r.logRadius (j+1)) (r.Y j) where
  bound := let t := radiusTime (r.logRadius (j+1)); let C := fieldCost B t s.δ
           ‖observe‖ * (C * (2*t) * C)
  nonneg := by
    have hc := cost_nonneg _ (pos (r.logRadius (j+1))) s.pos hb
    have ht := pos (r.logRadius (j+1))
    exact mul_nonneg (norm_nonneg observe) (mul_nonneg (mul_nonneg hc (mul_nonneg zero_le_two ht.le)) hc)
  size t ht z := by
    rw [← Real.norm_eq_abs]
    have hh := r.bound_field h hj hb hu ht z
    have hp := (norm_nonneg _).trans hh
    have ha := norm_connector v.p.a (r.upper_time ht)
    have ho := observe.le_opNorm (r.velocity j t z)
    refine ho.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg observe))
    rw [velocity]
    refine (norm_mul_le _ _).trans ?_
    exact mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hh ha (norm_nonneg _) hp)) hh
      (norm_nonneg _) (mul_nonneg hp ((norm_nonneg _).trans ha))
  meas _ ht := measurable_constant (r.measurable_velocity h hj ht)
  cont z := observe.continuous.comp_continuousOn (r.velocity_cont h hj hd z)

include h hj hd in
theorem mode_deriv {x : ℝ} (hx : x ∈ Ioo (r.logRadius j) (r.logRadius (j+1))) (z : Z) :
    HasDerivAt (fun t => r.X j t z) (r.Y j x z) x :=
  observe.hasFDerivAt.comp_hasDerivAt x (r.field_deriv h hj hd hx z)

end Critical.Shield.Alarm.Visit.Retained
