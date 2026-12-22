import Critical.AlarmTransported
import Critical.AlarmTransportDerivatives

/-! Apply the vector product rule to the true screened potential.
The field and its velocity are only required to be measurable on
fixed vectors, as follows from the measurable resolvent. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1250000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

namespace Visit.Retained
variable (r : v.Retained)


local notation "μ" => (law P : Measure (Space Ω))

def pairInsertion (j : ℕ) (x y : ℝ) :=
  pairDerivative μ (r.field j x) (r.velocity j x) y

def cubicInsertion (j : ℕ) (x y : ℝ) :=
  cubicDerivative μ (r.field j x) (r.velocity j x) v.p.a (r.profile j x) x y

theorem projected_flow (h : v.p.Origin W φ L B) {j : ℕ} (hj : j ≤ r.k) (y : ℝ) :
    ContinuousOn (r.pairKernel y j) (Icc (r.logRadius j) (r.logRadius (j+1))) ∧
    ContinuousOn (r.cubicKernel y j) (Icc (r.logRadius j) (r.logRadius (j+1))) ∧
    ∀ x ∈ Ioo (r.logRadius j) (r.logRadius (j+1)),
      HasDerivAt (r.pairKernel y j) (r.pairInsertion j x y) x ∧
      HasDerivAt (r.cubicKernel y j) (r.cubicInsertion j x y) x := by
  obtain ⟨G,hG,hk,ha⟩ := h.reference j
  have hd : (v.p.pre j).ref.D = v.p.a.D := by rw [ha,hk,matrixKinetic_eq_heat]
  have hu := h.bounded j ((hj.trans r.prior).trans v.inside.le)
  have hc := div_nonneg q.setup.bound (micro_pos h.start.hl h.start.hb v.p.i).le
  let t := radiusTime (r.logRadius (j+1))
  let C := fieldCost (q.setup.potential/micro L B v.p.i) t q.setup.δ
  have ht : 0 < t := Mass.pos _
  have hs := q.setup.pos
  have hC : 0 ≤ C := by
    unfold C fieldCost
    exact add_nonneg hc (mul_nonneg (mul_nonneg hc (div_nonneg ht.le (by positivity))) hc)
  let T := (ContinuousLinearMap.apply ℂ UnitTorusL2 unitVector).restrictScalars ℝ
  have he : ‖unitVector‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _
  have hb (x : ℝ) (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (z : Space Ω) :
      ‖r.field j x z unitVector‖ ≤ C := by
    refine ((r.field j x z).le_opNorm _).trans ?_
    rw [he,mul_one]
    exact r.bound_field h.regular hj hc hu hx z
  have hv (x : ℝ) (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (z : Space Ω) :
      ‖r.velocity j x z unitVector‖ ≤ C * (2*t) * C := by
    refine ((r.velocity j x z).le_opNorm _).trans ?_
    rw [he,mul_one,velocity]
    have hh := r.bound_field h.regular hj hc hu hx z
    have hh' := norm_connector v.p.a (r.upper_time hx)
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul hh hh' (norm_nonneg _) hC)) hh
      (norm_nonneg _) (by positivity))
  let c : Mass.Column (r.logRadius j) (r.logRadius (j+1)) (r.field j) :=
    ⟨r.xMoment h.regular hj hd hc hu,
      ⟨C,hC,hb,fun _ hx => r.measurable_field h.regular hj hx unitVector,
        fun z => T.continuous.comp_continuousOn (r.field_cont h.regular hj hd z)⟩⟩
  let w : Mass.Column (r.logRadius j) (r.logRadius (j+1)) (r.velocity j) :=
    ⟨r.yMoment h.regular hj hd hc hu,
      ⟨C*(2*t)*C,by positivity,hv,fun _ hx => r.measurable_velocity h.regular hj hx unitVector,
        fun z => T.continuous.comp_continuousOn (r.velocity_cont h.regular hj hd z)⟩⟩
  have hd' (x : ℝ) (hx : x ∈ Ioo (r.logRadius j) (r.logRadius (j+1))) (z : Space Ω) :
      HasDerivAt (fun s => r.field j s z unitVector) (r.velocity j x z unitVector) x :=
    T.hasFDerivAt.comp_hasDerivAt x (r.field_deriv h.regular hj hd hx z)
  have hx' (x : ℝ) (hx : x ∈ Ioo (r.logRadius j) (r.logRadius (j+1))) :=
    r.mode_deriv h.regular hj hd hx
  exact ⟨c.two_cont μ y,c.three_cont μ v.p.a y,fun _ hx =>
    ⟨c.two_deriv μ w hd' hx' y hx,c.three_deriv μ w hd' hx' v.p.a y hx⟩⟩

end Visit.Retained
end Critical.Shield.Alarm
