import Critical.AlarmMassGenerator
import Critical.AlarmSourceVelocity

/-! Fourier diagonal observables for the actual screened flow. The
derivative and the dominating estimates are local on each closed arc. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)

def obs (k : Grid 4) : UnitTorusOperator →L[ℝ] ℝ :=
  let e := torusOperatorMode 1 k
  Complex.reCLM.comp (((innerSL ℂ e).comp (ContinuousLinearMap.apply ℂ UnitTorusL2 e)).restrictScalars ℝ)

def X (k : Grid 4) (t : ℝ) (z : Z) := obs k (r.field j t z)
def Y (k : Grid 4) (t : ℝ) (z : Z) := obs k (r.velocity j t z)
def M (k : Grid 4) (t : ℝ) := ∫ z, X r j k t z ∂μ
def L (k : Grid 4) (t : ℝ) := ∫ z, Y r j k t z ∂μ

structure Valid : Prop where
  regular : Regular v.p
  index : j ≤ r.k
  kinetic : (v.p.pre j).ref.D = v.p.a.D
  bounded : ∃ B, 0 ≤ B ∧ ∀ z, ‖(v.p.pre j).V z‖ ≤ B
  symm : ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    ∀ z u w, ⟪r.field j t z u,w⟫_ℂ = ⟪u,r.field j t z w⟫_ℂ

variable {r j}

local notation "I" => Icc (r.logRadius j) (r.logRadius (j+1))
local notation "I'" => Ioo (r.logRadius j) (r.logRadius (j+1))

namespace Valid
variable (h : Valid r j)
include h

theorem moments (k : Grid 4) :
    Nonempty (Moment (r.logRadius j) (r.logRadius (j+1)) (X r j k)) ∧
    Nonempty (Moment (r.logRadius j) (r.logRadius (j+1)) (Y r j k)) := by
  obtain ⟨B,hb,hu⟩ := h.bounded
  let t := radiusTime (r.logRadius (j+1))
  let C := Visit.Retained.fieldCost B t s.δ
  have ht : 0 < t := pos _
  have hδ := s.pos
  have hc : 0 ≤ C := by unfold C Visit.Retained.fieldCost; positivity
  let e := torusOperatorMode 1 k
  constructor
  · refine ⟨⟨‖obs k‖*C,by positivity,?_,?_,?_⟩⟩
    · intro u hs z
      rw [← Real.norm_eq_abs]
      exact ((obs k).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (r.bound_field h.regular h.index hb hu hs z) (norm_nonneg _))
    · intro u hs
      exact Complex.continuous_re.measurable.comp ((innerSL ℂ e).measurable.comp
        (r.measurable_field h.regular h.index hs e))
    · exact fun z => (obs k).continuous.comp_continuousOn
        (r.field_cont h.regular h.index h.kinetic z)
  · refine ⟨⟨‖obs k‖*(C*(2*t)*C),by positivity,?_,?_,?_⟩⟩
    · intro u hs z
      rw [← Real.norm_eq_abs]
      refine ((obs k).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have hh := r.bound_field h.regular h.index hb hu hs z
      have ha := norm_connector v.p.a (r.upper_time hs)
      rw [Visit.Retained.velocity]
      exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hh ha (norm_nonneg _) hc)) hh (norm_nonneg _) (by positivity))
    · intro u hs
      exact Complex.continuous_re.measurable.comp ((innerSL ℂ e).measurable.comp
        (r.measurable_velocity h.regular h.index hs e))
    · exact fun z => (obs k).continuous.comp_continuousOn
        (r.velocity_cont h.regular h.index h.kinetic z)

theorem deriv (k : Grid 4) {t : ℝ} (ht : t ∈ I') (z : Z) :
    HasDerivAt (fun x => X r j k x z) (Y r j k t z) t :=
  (obs k).hasFDerivAt.comp_hasDerivAt _ (r.field_deriv h.regular h.index h.kinetic ht z)

variable [IsProbabilityMeasure μ]

theorem cont (k : Grid 4) : ContinuousOn (M r j k) I ∧ ContinuousOn (L r j k) I := by
  obtain ⟨⟨x⟩,⟨y⟩⟩ := h.moments k
  exact ⟨x.mean_cont,y.mean_cont⟩

theorem avg (k : Grid 4) {t : ℝ} (ht : t ∈ I') :
    HasDerivAt (M r j k) (L r j k t) t := by
  obtain ⟨⟨x⟩,⟨y⟩⟩ := h.moments k
  exact x.mean_deriv y (fun _ hs z => h.deriv k hs z) ht

end Valid
end Critical.TwoLoop.Physical
