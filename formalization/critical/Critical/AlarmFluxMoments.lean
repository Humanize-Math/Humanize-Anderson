import Critical.AlarmFluxVelocity
import Critical.AlarmFluxJumpMoment
import Critical.JointScanArcs

/-! Regularity on any subinterval of a marked scan. The bounds in
this module need only be finite at a fixed cutoff. -/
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

local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

variable (r : Scan.Track v)

theorem velocity_meas (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (u : UnitTorusL2) :
    Measurable (fun z => velocity r j x z u) := by
  have hm := r.measurable_field h.regular hj hx
  have hn := J_meas r h hj hx
  exact (measurable_operator_apply_random _ hn
    ((connector v.p.a x).measurable.comp (hm u))).add (measurable_operator_apply_random _ hm
    ((connector v.p.a x).measurable.comp (hn u)))

theorem bounded (h : v.p.Origin W φ L B) (hj : j ≤ r.k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)), ∀ z,
    ‖J r j x z‖ ≤ C ∧ ‖velocity r j x z‖ ≤ C := by
  obtain ⟨A,hA,hf⟩ := r.bounded h hj
  let t := v.p.r.t (j+1)
  let M := q.setup.potential/micro L B v.p.i
  let D := t/(10*q.setup.δ)
  let C := (1+M*D)^2
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) q.setup.pos
  have hm : 0 ≤ M := div_nonneg q.setup.bound (micro_pos h.start.hl h.start.hb v.p.i).le
  have ht : 0 < t := v.p.r.pos _
  have hD : 0 ≤ D := div_nonneg ht.le hd.le
  have hc : 0 ≤ C := sq_nonneg _
  have h₁ : ‖(1 : UnitTorusOperator)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by simp)
  refine ⟨max C (C*(2*t)*A+A*(2*t)*C),by positivity,?_⟩
  intro x hx z
  let p := r.medium h hj hx z
  have hU : ‖p.U‖ ≤ M := by
    rw [show p.U = _ from (r.medium_eq h hj hx z).1]
    exact h.bounded _ ((hj.trans r.prior).trans v.inside.le) z
  have he : ‖J r j x z‖ ≤ C := by
    rw [J_medium r h hj hx z]
    have hr : ‖p.step.R‖ ≤ D :=
      (p.R_norm hd).trans (div_le_div_of_nonneg_right (r.interval hx).2 hd.le)
    have hu : ‖1-p.U*p.step.R‖ ≤ 1+M*D :=
      (norm_sub_le _ _).trans (add_le_add h₁
        ((norm_mul_le _ _).trans (mul_le_mul hU hr (norm_nonneg _) hm)))
    have hv : ‖1-p.step.R*p.U‖ ≤ 1+M*D :=
      (norm_sub_le _ _).trans (add_le_add h₁
        ((norm_mul_le _ _).trans ((mul_le_mul hr hU (norm_nonneg _) hD).trans_eq (mul_comm _ _))))
    exact (norm_mul_le _ _).trans ((mul_le_mul hu hv (norm_nonneg _) (by positivity)).trans_eq (sq _).symm)
  have hh : ‖connector v.p.a x‖ ≤ 2*t := norm_connector v.p.a (r.interval hx).2
  have hg := (hf x hx z).1
  refine ⟨le_max_of_le_left he,le_max_of_le_right ((norm_add_le _ _).trans (add_le_add ?_ ?_))⟩
  · exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul he hh (norm_nonneg _) hc)) hg (norm_nonneg _) (by positivity))
  · exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hg hh (norm_nonneg _) hA)) he (norm_nonneg _) (by positivity))

variable {R T a b : ℝ}

def eval (d : Scan.Probe R T) : UnitTorusOperator →L[ℝ] ℝ := (R^2)⁻¹ • d.eval

variable (d : Scan.Probe R T)

def reading (j : ℕ) (x : ℝ) : Space Ω → ℝ :=
  centeredKernelStatistic (supply P) (fun z => eval d (J r j x z))

def drift (j : ℕ) (x : ℝ) : Space Ω → ℝ :=
  centeredKernelStatistic (supply P) (fun z => eval d (velocity r j x z))

theorem path_moments (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (ab : Icc a b ⊆ Icc (r.logRadius j) (r.logRadius (j+1))) :
    Nonempty (Moment a b (fun t z => eval d (J r j t z))) ∧
    Nonempty (Moment a b (fun t z => eval d (velocity r j t z))) ∧
    ∀ x ∈ Ioo a b, ∀ z, HasDerivAt (fun t => eval d (J r j t z))
      (eval d (velocity r j x z)) x := by
  obtain ⟨C,hC,hb⟩ := bounded r h hj
  have hf (z) : ContinuousOn (fun s => r.field j s z) (Icc (r.logRadius j) (r.logRadius (j+1))) :=
    fun s hs => (r.flow h hj hs z).continuousWithinAt
  have hm (z) : ContinuousOn (fun s => J r j s z) (Icc (r.logRadius j) (r.logRadius (j+1))) :=
    Flux.continuous h (hj.trans r.prior) z true
  have hv (z) : ContinuousOn (fun s => velocity r j s z) (Icc (r.logRadius j) (r.logRadius (j+1))) :=
    (((hm z).mul (continuous_connector _).continuousOn).mul (hf z)).add
      (((hf z).mul (continuous_connector _).continuousOn).mul (hm z))
  refine ⟨⟨⟨‖eval d‖*C,by positivity,?_,?_,?_⟩⟩,
    ⟨⟨‖eval d‖*C,by positivity,?_,?_,?_⟩⟩,?_⟩
  · intro x hx z
    rw [← Real.norm_eq_abs]
    exact ((eval d).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hb _ (ab hx) z).1) (norm_nonneg _))
  · intro x hx
    exact measurable_const.mul (d.meas (J_meas r h hj (ab hx)))
  · exact fun z => (eval d).continuous.comp_continuousOn ((hm z).mono ab)
  · intro x hx z
    rw [← Real.norm_eq_abs]
    exact ((eval d).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hb _ (ab hx) z).2) (norm_nonneg _))
  · intro x hx
    exact measurable_const.mul (d.meas (velocity_meas r h hj (ab hx)))
  · exact fun z => (eval d).continuous.comp_continuousOn ((hv z).mono ab)
  · intro x hx z
    have hh := ab (Ioo_subset_Icc_self hx)
    rw [← velocity_eq r h hj hh z]
    exact (eval d).hasFDerivAt.comp_hasDerivAt x (Flux.derivative h (hj.trans r.prior) hh z true)

end Critical.Shield.Alarm.OffBall.Source.Mark

