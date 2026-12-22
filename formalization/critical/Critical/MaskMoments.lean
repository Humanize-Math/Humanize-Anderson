import Critical.MaskPartitionGeometry
import PAM4D.BoundedKernelIntegral

/-! Composition rules for the two spatial second moments used in IMS.
The kernel bound at a fixed cutoff does not enter the final constants. -/
noncomputable section
namespace Critical.Shield
open FixedMass PAM4D MeasureTheory
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

def HasMoment (T : UnitTorusOperator) (D : ℝ) : Prop :=
  ∃ k : Moments D, T = k.operator

private abbrev μ : Measure UnitTorus := volume

namespace Moments
variable {D E : ℝ} (k : Moments D) (l : Moments E)

private theorem slice (f : UnitTorus → UnitTorus × UnitTorus) (hf : Measurable f) :
    Integrable (fun y => ‖k.N (f y)‖ * dist (f y).1 (f y).2 ^ 2) μ := by
  let R := Metric.diam (Set.univ : Set UnitTorus)
  have hm : Measurable (fun y => ‖k.N (f y)‖ * dist (f y).1 (f y).2 ^ 2) :=
    (k.measurable.comp hf).norm.mul ((hf.fst.dist hf.snd).pow_const _)
  refine (integrable_const (k.B*R^2)).mono' hm.aestronglyMeasurable (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (k.bounded _) (pow_le_pow_left₀ dist_nonneg
    (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)) 2)
    (sq_nonneg _) k.bound_nonneg

private theorem sum_bound (f : UnitTorus → UnitTorus × UnitTorus) (hf : Measurable f)
    (hk : (∫ y, ‖k.N (f y)‖ * dist (f y).1 (f y).2 ^ 2 ∂μ) ≤ D)
    (hl : (∫ y, ‖l.N (f y)‖ * dist (f y).1 (f y).2 ^ 2 ∂μ) ≤ E) :
    (∫ y, ‖k.N (f y)+l.N (f y)‖ * dist (f y).1 (f y).2 ^ 2 ∂μ) ≤ D+E := by
  refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity)
    ((k.slice f hf).add (l.slice f hf)) (.of_forall fun y => ?_)).trans ?_
  · simp only [Pi.add_apply]
    exact (mul_le_mul_of_nonneg_right (norm_add_le _ _) (sq_nonneg _)).trans_eq (add_mul _ _ _)
  · simp only [Pi.add_apply,integral_add (k.slice f hf) (l.slice f hf)]
    exact add_le_add hk hl

def plus : Moments (D+E) where
  N := k.N+l.N
  B := k.B+l.B
  bound_nonneg := add_nonneg k.bound_nonneg l.bound_nonneg
  measurable := k.measurable.add l.measurable
  bounded := fun z => (norm_add_le _ _).trans (add_le_add (k.bounded z) (l.bounded z))
  row := by
    filter_upwards [k.row,l.row] with x hx hy
    exact k.sum_bound l (fun y => (x,y)) (measurable_const.prodMk measurable_id) hx hy
  column := by
    filter_upwards [k.column,l.column] with y hx hy
    exact k.sum_bound l (fun x => (x,y)) (measurable_id.prodMk measurable_const) hx hy

theorem plus_operator : k.operator + l.operator = (k.plus l).operator := by
  ext f : 1
  change k.operator f + l.operator f = (k.plus l).operator f
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (k.operator f) (l.operator f),
    boundedIntegralKernelOperator_coe k.measurable k.bound_nonneg k.bounded f,
    boundedIntegralKernelOperator_coe l.measurable l.bound_nonneg l.bounded f,
    boundedIntegralKernelOperator_coe (k.plus l).measurable (k.plus l).bound_nonneg
      (k.plus l).bounded f] with x hx h1 h2 h3
  rw [hx,show (k.plus l).operator f x = _ from h3]
  change k.operator f x + l.operator f x = _
  rw [show k.operator f x = _ from h1,show l.operator f x = _ from h2]
  simp only [boundedIntegralKernelFn,plus,Pi.add_apply,add_mul,integral_add
    (boundedIntegralKernel_slice k.measurable k.bounded f x)
    (boundedIntegralKernel_slice l.measurable l.bounded f x)]

def scale {c : ℝ} (hc : 0 ≤ c) : Moments (c*D) where
  N := fun z => (c:ℂ)*k.N z
  B := c*k.B
  bound_nonneg := mul_nonneg hc k.bound_nonneg
  measurable := measurable_const.mul k.measurable
  bounded := fun z => by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (k.bounded z) hc
  row := by
    filter_upwards [k.row] with x hx
    simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hc,mul_assoc,integral_const_mul]
      using mul_le_mul_of_nonneg_left hx hc
  column := by
    filter_upwards [k.column] with y hy
    simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hc,mul_assoc,integral_const_mul]
      using mul_le_mul_of_nonneg_left hy hc

theorem scale_operator {c : ℝ} (hc : 0 ≤ c) :
    (c:ℂ) • k.operator = (k.scale hc).operator := by
  ext f : 1
  refine ext_inner_left ℂ fun g => ?_
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,operator,operator,
    boundedIntegralKernelOperator_inner,boundedIntegralKernelOperator_inner,← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun z => by dsimp only [scale]; ring

end Moments

namespace HasMoment
variable {D E : ℝ} {T U : UnitTorusOperator}

theorem zero : HasMoment 0 0 := by
  let k : Moments 0 := {
    N := fun _ => 0
    B := 0
    bound_nonneg := le_rfl
    measurable := measurable_const
    bounded := fun _ => le_of_eq (norm_zero)
    row := .of_forall fun _ => by simp
    column := .of_forall fun _ => by simp }
  refine ⟨k,?_⟩
  ext f : 1
  refine ext_inner_left ℂ fun g => ?_
  rw [Moments.operator,boundedIntegralKernelOperator_inner]
  simp [k]

theorem mono (h : HasMoment T D) (hde : D ≤ E) : HasMoment T E := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨⟨k.N,k.B,k.bound_nonneg,k.measurable,k.bounded,
    k.row.mono fun _ hx => hx.trans hde,k.column.mono fun _ hy => hy.trans hde⟩,rfl⟩

theorem add (h : HasMoment T D) (h' : HasMoment U E) : HasMoment (T+U) (D+E) := by
  obtain ⟨k,rfl⟩ := h
  obtain ⟨l,rfl⟩ := h'
  exact ⟨k.plus l,k.plus_operator l⟩

theorem smul (h : HasMoment T D) {c : ℝ} (hc : 0 ≤ c) : HasMoment ((c:ℂ) • T) (c*D) := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨k.scale hc,k.scale_operator hc⟩

end HasMoment
end Critical.Shield

