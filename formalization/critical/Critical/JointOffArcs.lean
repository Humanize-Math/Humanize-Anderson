import Critical.JointOffTesting
import Critical.JointOffIntegrals

/-! The two kinds of increments of a centered probe on the physical
path. Shortened (and zero length) arcs are allowed on either side. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  (r : v.Retained) {j : ℕ} {x : ℝ}

variable {R T a b : ℝ} (d : Probe R T)

def reading (j : ℕ) (x : ℝ) : Space Ω → ℝ :=
  centeredKernelStatistic (supply P) (fun z => d.eval (r.field j x z))

def drift (j : ℕ) (x : ℝ) : Space Ω → ℝ :=
  centeredKernelStatistic (supply P) (fun z => d.eval (r.velocity j x z))

theorem drift_eq (j : ℕ) {x : ℝ} (hR : Real.exp x ≤ R) :
    drift r d j x = slope r j x (d.test (radiusTime x/8)) :=
  (d.observed_eq _ (Force.eighth x)
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hR _) (by norm_num)) _).symm

theorem path_moments (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (ab : Icc a b ⊆ Icc (r.logRadius j) (r.logRadius (j+1))) :
    Nonempty (Moment a b (fun t z => d.eval (r.field j t z))) ∧
    Nonempty (Moment a b (fun t z => d.eval (r.velocity j t z))) ∧
    ∀ x ∈ Ioo a b, ∀ z, HasDerivAt (fun t => d.eval (r.field j t z)) (d.eval (r.velocity j x z)) x := by
  obtain ⟨G,hG,hk,ha⟩ := h.reference j
  have hd : (v.p.pre j).ref.D = v.p.a.D := by rw [ha,hk,matrixKinetic_eq_heat]
  have hu := h.bounded j ((hj.trans r.prior).trans v.inside.le)
  have hc := div_nonneg q.setup.bound (micro_pos h.start.hl h.start.hb v.p.i).le
  let t := radiusTime (r.logRadius (j+1))
  let C := Visit.Retained.fieldCost (q.setup.potential/micro L B v.p.i) t q.setup.δ
  have ht : 0 < t := Mass.pos _
  have hs := q.setup.pos
  have hC : 0 ≤ C :=
    add_nonneg hc (mul_nonneg (mul_nonneg hc (div_nonneg ht.le (by positivity))) hc)
  refine ⟨⟨⟨‖d.eval‖*C,by positivity,?_,?_,?_⟩⟩,
    ⟨⟨‖d.eval‖*(C*(2*t)*C),by positivity,?_,?_,?_⟩⟩,?_⟩
  · intro x hx z
    rw [← Real.norm_eq_abs]
    exact (d.eval.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (r.bound_field h.regular hj hc hu (ab hx) z) (norm_nonneg _))
  · intro x hx
    exact d.meas (r.measurable_field h.regular hj (ab hx))
  · intro z
    exact d.eval.continuous.comp_continuousOn ((r.field_cont h.regular hj hd z).mono ab)
  · intro x hx z
    rw [← Real.norm_eq_abs]
    have hh := r.bound_field h.regular hj hc hu (ab hx) z
    have hh' := norm_connector v.p.a (r.upper_time (ab hx))
    refine (d.eval.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [Visit.Retained.velocity]
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul hh hh' (norm_nonneg _) hC))
      hh (norm_nonneg _) (by positivity))
  · intro x hx
    exact d.meas (r.measurable_velocity h.regular hj (ab hx))
  · intro z
    exact d.eval.continuous.comp_continuousOn ((r.velocity_cont h.regular hj hd z).mono ab)
  · intro x hx z
    have hl := ab (left_mem_Icc.mpr (hx.1.trans hx.2).le)
    have hr := ab (right_mem_Icc.mpr (hx.1.trans hx.2).le)
    exact d.eval.hasFDerivAt.comp_hasDerivAt x
      (r.field_deriv h.regular hj hd ⟨hl.1.trans_lt hx.1,hx.2.trans_le hr.2⟩ z)

theorem arc_paid (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (ab : Icc a b ⊆ Icc (r.logRadius j) (r.logRadius (j+1))) (hab : a ≤ b)
    {ε τ M t : ℝ} (he : 0 ≤ ε) (hτ : 0 < τ) (hm : 0 ≤ M) (ht : 0 ≤ t)
    (hb : ∀ s ∈ Icc a b, ∀ z, |drift r d j s z| ≤ M)
    (hp : ∀ s ∈ Icc a b, (supply P).real {z | t < |drift r d j s z|} ≤ ε) :
    (supply P).real {z | (b-a)*t + τ < |reading r d j b z - reading r d j a z|} ≤
      (b-a)*M*ε/τ := by
  obtain ⟨⟨u⟩,⟨w⟩,hd⟩ := path_moments r d h hj ab
  exact u.centered_transfer _ w hab hd he hτ hm ht hb hp

theorem place_jump (h : v.p.Origin W φ L B) (hj : j < r.k) (hR : crossRadius v.p.r j ≤ R) :
    let x := r.logRadius (j+1)
    (fun z => reading r d (j+1) x z - reading r d j x z) =
      pulse r j (d.test (radiusTime x/8)) := by
  intro x
  have he : Real.exp x ≤ R := by
    unfold x Visit.Retained.logRadius
    rw [if_pos (show j+1 ≤ r.k from hj),Real.exp_log (Real.sqrt_pos.mpr (v.p.r.pos _))]
    exact hR
  have hl := r.ordered j hj.le
  have hr := r.ordered (j+1) hj
  obtain ⟨⟨u⟩,_,_⟩ := path_moments r d h hj.le (Set.Subset.refl _)
  obtain ⟨⟨w⟩,_,_⟩ := path_moments r d h hj (Set.Subset.refl _)
  rw [pulse_eq,d.observed_eq _ (Force.eighth x) (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos _).le he _) (by norm_num))]
  funext z
  simp only [reading,centeredKernelStatistic,map_sub]
  rw [integral_sub (w.int (left_mem_Icc.mpr hr)) (u.int (right_mem_Icc.mpr hl))]
  ring

end Critical.Shield.Alarm.OffBall.Source
