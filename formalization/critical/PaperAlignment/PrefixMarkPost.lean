import PaperAlignment.PrefixMarkReading

/-! The marked operator at a completed decision is the Gram product
of the outgoing solution operators on the original noise tape. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}

open Trajectory.FirstContact.Contact
attribute [local instance] Critical.fourier_separable

theorem outgoing_product (ho : v.p.Origin W φ L B)
    (p : Post v.p v.j (decision v)) (z : Space Ω) :
    J (full v) (v.j+1) (decision v) z = product (p.medium z) := by
  let X := decision v
  have he := Flux.factor (U:=(v.p.pre (v.j+1)).V z)
    (Flux.base ho (v.j+1) X) (p.inverse z) (by
      intro u
      change (v.p.pre (v.j+1)).ref.D u + (v.p.pre (v.j+1)).V z (u:UnitTorusL2) +
        Screen.corr v.p.a (radiusTime X) (u:UnitTorusL2) =
        (v.p.pre (v.j+1)).ref.D u + Screen.corr v.p.a (radiusTime X) (u:UnitTorusL2) +
          (v.p.pre (v.j+1)).V z (u:UnitTorusL2)
      rw [add_right_comm])
  let T := Flux.K v X
  let U := (v.p.pre (v.j+1)).V z
  change (1+effectivePotential T (-U)*T)*(1+T*effectivePotential T (-U)) = _
  rw [he.1,he.2,product,← p.potential z]

theorem outgoing_J_meas (ho : v.p.Origin W φ L B)
    (p : Post v.p v.j (decision v)) (u : UnitTorusL2) :
    Measurable (fun z => J (full v) (v.j+1) (decision v) z u) := by
  simp_rw [outgoing_product ho p]
  exact product_measurable (v.p.pre (v.j+1)) _ p.same p.potential u

theorem outgoing_J_control (ho : v.p.Origin W φ L B)
    (p : Post v.p v.j (decision v)) :
    HeatBudget.Controlled (J (full v) (v.j+1) (decision v)) := by
  let C := q.setup.potential/micro L B v.p.i
  have hc : 0 ≤ C := div_nonneg q.setup.bound (micro_pos ho.start.hl ho.start.hb _).le
  let A := radiusTime (decision v) / (10*q.setup.δ)
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have ha : 0 ≤ A := div_nonneg (Mass.pos _).le hd.le
  refine ⟨outgoing_J_meas ho p,⟨(1+C*A)*(1+A*C),by positivity,?_⟩,?_⟩
  · intro z f
    rw [outgoing_product ho p]
    have hU : ‖(p.medium z).U‖ ≤ C := by rw [p.potential]; exact ho.bounded _ v.inside z
    have hR : ‖(p.medium z).step.R‖ ≤ A := (p.medium z).R_norm hd
    refine ((product (p.medium z)).le_opNorm f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    apply (norm_mul_le _ _).trans
    apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
    · exact (norm_sub_le _ _).trans (add_le_add (ContinuousLinearMap.norm_id_le) ((norm_mul_le _ _).trans
        (mul_le_mul hU hR (norm_nonneg _) hc)))
    · exact (norm_sub_le _ _).trans (add_le_add (ContinuousLinearMap.norm_id_le) ((norm_mul_le _ _).trans
        (mul_le_mul hR hU (norm_nonneg _) ha)))
  intro z f g
  rw [outgoing_product ho p]
  exact product_symm _ _ _

theorem outgoing_change_meas (ho : v.p.Origin W φ L B)
    (p : Post v.p v.j (decision v)) :
    Measurable (joint (changeAt (full v) v.j)) := by
  let x := decision v
  have hu : Measurable (joint (sample (Force.eighth x) (full v) (v.j+1) x)) :=
    measurable_const.mul (Complex.continuous_re.measurable.comp
      (measurable_physicalHeatKernelField (Force.eighth x) _ (outgoing_J_meas ho p)))
  have hl : Measurable (joint (sample (Force.eighth x) (full v) v.j x)) :=
    measurable_const.mul (Complex.continuous_re.measurable.comp
      (measurable_physicalHeatKernelField (Force.eighth x) _
        (J_meas (full v) ho (le_refl v.j) (at_decision v))))
  exact hu.sub hl

end Critical.Shield.Alarm.OffBall.Source.Mark
