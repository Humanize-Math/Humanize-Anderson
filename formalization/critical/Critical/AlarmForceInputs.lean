import Critical.AlarmForceConnector
import Critical.AlarmForceFubini

/-! The two microscopic entries integrated against a residual connector. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set ShortTest
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

set_option maxHeartbeats 360000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]


namespace Force
variable {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}

def left (V : Z → UnitTorusOperator) (x : ℝ) (u : UnitTorusL2) (z : Z)
    (y : UnitTorus × UnitTorus) := ⟪V z u,H x y.1⟫_ℂ

def right (V : Z → UnitTorusOperator) (x : ℝ) (z : Z)
    (y : UnitTorus × UnitTorus) := ⟪H x y.2,V z unitVector⟫_ℂ

def split (V : Z → UnitTorusOperator) (x : ℝ) (u : UnitTorusL2) (z : Z)
    (y : UnitTorus × UnitTorus) := left V x u z y * right V x z y

omit [MeasurableSpace Z] in
theorem resolve_split (he : ∀ z, D z = V z * connector a x * V z)
    (hs : ∀ z u v, ⟪V z u,v⟫_ℂ = ⟪u,V z v⟫_ℂ) (u : UnitTorusL2) (z : Z) :
    ⟪u,D z unitVector⟫_ℂ = Mixed.against (kernel a x) (split V x u) volume z := by
  rw [he,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,← hs,← resolve]
  apply integral_congr_ae
  filter_upwards with y
  unfold split left right
  ring

theorem compact_bound {E : Type} [TopologicalSpace E] [CompactSpace E] {G : Type}
    [NormedAddCommGroup G] {f : E → G} (hc : Continuous f) :
    ∃ B, 0 ≤ B ∧ ∀ y, ‖f y‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_range hc.norm).bddAbove
  exact ⟨|B|,abs_nonneg _,fun y => (hB (Set.mem_range_self y)).trans (le_abs_self _)⟩

theorem kernel_bound (a : RealAxis.HeatSymbol) (x : ℝ) : ∃ B, CBound (kernel a x) B := by
  obtain ⟨B,hB,hb⟩ := compact_bound (kernel_cont a x)
  exact ⟨B,(kernel_cont a x).measurable,hB,hb⟩

structure Inputs (V D : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x : ℝ) : Prop where
  field : Observable V
  derivative : Observable D
  measurable : ∀ f, Measurable (fun z => V z f)
  symm : ∀ z u v, ⟪V z u,v⟫_ℂ = ⟪u,V z v⟫_ℂ
  split : ∀ z, D z = V z * connector a x * V z

namespace Inputs
variable (h : Inputs V D a x)
include h

theorem point (μ : Measure Z) (p : UnitTorus) :
    ∃ B, CBound (fun z => evaluation μ V x z p) B := by
  obtain ⟨B,hB,hb⟩ := h.field.eval_bound μ x
  have hm : Mixed (evaluation μ V x) B := ⟨h.field.eval_meas μ x,hB,hb⟩
  exact ⟨B,hm.section₁ p⟩

theorem scalar (μ : Measure Z) :
    ∃ B, CBound (fun z => (centeredMode μ V z:ℂ)) B := by
  obtain ⟨B,hb⟩ := h.field.center_bound μ
  refine ⟨|B|,Complex.continuous_ofReal.measurable.comp (h.field.center_meas μ),abs_nonneg _,?_⟩
  intro z
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (hb z).trans (le_abs_self _)

theorem mixed (u : UnitTorusL2) : ∃ C, Mixed (Force.split V x u) C := by
  obtain ⟨C,hC,hc⟩ := compact_bound (h_cont x)
  obtain ⟨B,hB⟩ := h.field.bound
  have hu (z : Z) (v : UnitTorusL2) : ‖V z v‖ ≤ |B| * ‖v‖ :=
    ((V z).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((hB z).trans (le_abs_self _)) (norm_nonneg _))
  have hm : Measurable (fun p : UnitTorusL2 × UnitTorusL2 => ⟪p.1,p.2⟫_ℂ) :=
    (continuous_fst.inner continuous_snd).measurable
  have h₁ : Mixed (left V x u) (|B| * ‖u‖ * C) := by
    refine ⟨hm.comp (((h.measurable u).comp measurable_fst).prodMk
      ((h_cont x).measurable.comp (measurable_fst.comp measurable_snd))),by positivity,?_⟩
    exact fun z y => (norm_inner_le_norm (V z u) (H x y.1)).trans
      (mul_le_mul (hu _ _) (hc _) (norm_nonneg _) (by positivity))
  have h₂ : Mixed (right V x) (C*(|B| * ‖unitVector‖)) := by
    refine ⟨hm.comp (((h_cont x).measurable.comp (measurable_snd.comp measurable_snd)).prodMk
      (h.field.meas.comp measurable_fst)),by positivity,?_⟩
    exact fun z y => (norm_inner_le_norm (H x y.2) (V z unitVector)).trans
      (mul_le_mul (hc _) (hu _ _) (norm_nonneg _) hC)
  exact ⟨_,h₁.product h₂⟩

end Inputs
end Force
end Critical.Shield.Alarm.Mass
