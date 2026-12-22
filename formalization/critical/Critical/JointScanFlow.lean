import Critical.JointScanTrack

/-! Regularity on the full pre-decision arc. Continuity and derivatives
are on the closed interval, so restriction to a partial arc does not
require differentiating a moving endpoint. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  (r : Track v) {j : ℕ} {x : ℝ}


namespace Track

theorem measurable_field (h : Regular v.p) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (u : UnitTorusL2) :
    Measurable (fun z => r.field j x z u) := by
  let d := v.p.pre j
  let g (z) := Classical.choice (r.exists_field h hj hx z)
  let R (z) := (g z).R
  have hr : Measurable R := d.inverse_measurable (Screen.corr v.p.a (radiusTime x))
    (fun z => (g z).eqn)
  have he (z) : r.field j x z = -d.V z + d.V z*R z*d.V z := r.field_eq j x z (g z)
  simp_rw [he]
  have hm := measurable_operator_apply_random R
    (fun y => hr.apply_continuousLinearMap y) (d.meas u)
  exact (d.meas u).neg.add (measurable_operator_apply_random d.V d.meas hm)

theorem measurable_velocity (h : Regular v.p) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (u : UnitTorusL2) :
    Measurable (fun z => r.velocity j x z u) := by
  have hm := r.measurable_field h hj hx
  exact measurable_operator_apply_random _ hm
    ((connector v.p.a x).measurable.comp (hm u))

theorem flow (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (z : Space Ω) :
    HasDerivWithinAt (fun t => r.field j t z) (r.velocity j x z)
      (Icc (r.logRadius j) (r.logRadius (j+1))) x := by
  obtain ⟨G,hG,hk,ha⟩ := h.reference j
  have hd : (v.p.pre j).ref.D = v.p.a.D := by rw [ha,hk,matrixKinetic_eq_heat]
  have hk : IsDomainInverse v.p.a.D (v.p.pre j).ref.G := by rw [← hd]; exact (v.p.pre j).ref.inv
  let U := (v.p.pre j).V z
  let K (t : ℝ) := green v.p.a (radiusTime t)
  have he (t : ℝ) (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
      IsUnit (1 - (-U)*K t) ∧ effectivePotential (K t) (-U) = r.field j t z := by
    obtain ⟨e⟩ := r.exists_field h.regular hj ht z
    rw [r.field_eq j t z e]
    apply Mass.frozen (Mass.inverse v.p.a hk (t := radiusTime t)) e.eqn
    intro u
    change (v.p.pre j).ref.D u + U (u:UnitTorusL2) +
      Screen.corr v.p.a (radiusTime t) (u:UnitTorusL2) =
      v.p.a.D u + Screen.corr v.p.a (radiusTime t) (u:UnitTorusL2) + U (u:UnitTorusL2)
    rw [hd,add_right_comm]
  rw [velocity,← (he _ hx).2]
  exact (effective_potential_derivative (deriv_green v.p.a x) (he _ hx).1).hasDerivWithinAt.congr
    (fun t ht => (he t ht).2.symm) (he _ hx).2.symm

theorem bounded (h : v.p.Origin W φ L B) (hj : j ≤ r.k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)), ∀ z,
    ‖r.field j x z‖ ≤ C ∧ ‖r.velocity j x z‖ ≤ C := by
  let t := v.p.r.t (j+1)
  let M := q.setup.potential/micro L B v.p.i
  let C := Visit.Retained.fieldCost M t q.setup.δ
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) q.setup.pos
  have hm : 0 ≤ M := div_nonneg q.setup.bound (micro_pos h.start.hl h.start.hb v.p.i).le
  have ht : 0 < t := v.p.r.pos _
  have hc : 0 ≤ C := by unfold C Visit.Retained.fieldCost; positivity
  refine ⟨max C (C*(2*t)*C),by positivity,?_⟩
  intro x hx z
  let p := r.medium h hj hx z
  have hU : ‖p.U‖ ≤ M := by
    rw [show p.U = _ from (r.medium_eq h hj hx z).1]
    exact h.bounded _ ((hj.trans r.prior).trans v.inside.le) z
  have he : ‖r.field j x z‖ ≤ C := by
    rw [← (r.medium_eq h hj hx z).2]
    have hr := (p.R_norm hd).trans (div_le_div_of_nonneg_right (r.interval hx).2 hd.le)
    exact (norm_add_le _ _).trans (add_le_add (by rw [norm_neg]; exact hU)
      ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hU hr (norm_nonneg _) hm)) hU (norm_nonneg _) (by positivity))))
  have hh : ‖connector v.p.a x‖ ≤ 2*t := norm_connector v.p.a (r.interval hx).2
  exact ⟨le_max_of_le_left he,le_max_of_le_right ((norm_mul_le _ _).trans
    (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul he hh (norm_nonneg _) hc)) he
      (norm_nonneg _) (by positivity)))⟩

end Track

end Critical.Shield.Alarm.OffBall.Source.Scan
