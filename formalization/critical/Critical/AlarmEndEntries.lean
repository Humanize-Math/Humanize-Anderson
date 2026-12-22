import Critical.AlarmEndDiagonal

/-! Exact endpoint representations of the scalar, row, column and
jointly tested observables. The deterministic shifts drop out of
connected cumulants of order at least two. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest
open scoped FixedMass ComplexConjugate InnerProductSpace Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 570000

variable {Z : Type} [MeasurableSpace Z] {V D : Z → UnitTorusOperator}
  {a : RealAxis.HeatSymbol} {x : ℝ} {μ : Measure Z}

def shift (μ : Measure Z) (V : Z → UnitTorusOperator) : ℂ :=
  Complex.ofReal (∫ z, Kernel.constant V z ∂μ)

def Rep (V : Z → UnitTorusOperator) (x : ℝ) (i : Node) (X : Z → ℂ) (c : ℂ) : Prop :=
  ∀ z, X z = measured V x i z - c

omit [MeasurableSpace Z] in
theorem col_rep (V : Z → UnitTorusOperator) (x : ℝ) (s : UnitTorus) :
    Rep V x (some s,none) (col V x s) 0 :=
  fun _ => (sub_zero _).symm

theorem probe_rep (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) (p : UnitTorus) :
    Rep V x (some p,none) (probe μ V x p) (shift μ V) := by
  intro z
  change ⟪H x p,centeredColumn μ V z⟫_ℂ = _
  rw [centeredColumn,inner_sub_right,inner_smul_right,h_unit,mul_one]
  rfl

namespace Inputs
variable (h : Inputs V D a x)
include h

theorem entry_rep (p r : UnitTorus) :
    Rep V x (some p,some r) (entry V x p r) 0 := by
  intro z
  rw [entry,h.symm,sub_zero]
  rfl

theorem row_rep (r : UnitTorus) :
    Rep V x (none,some r) (row V x r) 0 := by
  intro z
  rw [row,h.symm,sub_zero]
  rfl

theorem conj_rep (μ : Measure Z) (q : UnitTorus) :
    Rep V x (none,some q) (conj ∘ probe μ V x q) (shift μ V) := by
  intro z
  rw [comp_apply,probe_rep μ V x q z,map_sub]
  change conj ⟪H x q,V z unitVector⟫_ℂ - conj (shift μ V) = _
  rw [inner_conj_symm,h.symm,shift,Complex.conj_ofReal]
  rfl

theorem mark_rep (μ : Measure Z) :
    Rep V x (none,none) (mark μ V) (shift μ V) := by
  intro z
  change (centeredMode μ V z:ℂ) = _
  rw [← h.field.center_mode μ]
  change ⟪unitVector,centeredColumn μ V z⟫_ℂ = _
  have he : ⟪unitVector,unitVector⟫_ℂ = 1 :=
    by rw [inner_self_eq_norm_sq_to_K,
      show ‖unitVector‖ = 1 from (torusOperatorMode_orthonormal 1).norm_eq_one _]
       simp
  rw [centeredColumn,inner_sub_right,inner_smul_right,he,mul_one]
  rfl

variable (μ : Measure Z) [IsProbabilityMeasure μ]
  {i j k l : Node} {X Y U T : Z → ℂ} {c d e f : ℂ}

theorem first_ends (hx : Rep V x i X 0) :
    (∫ z, X z ∂μ) = ∫ z, testing x ![i] z * tensor μ V x z := by
  have he := h.tested_cumulant μ ![i]
  rw [uvOrderedCumulant_fin_one] at he
  refine Eq.trans ?_ he
  exact integral_congr_ae (.of_forall fun z => (hx z).trans (sub_zero _))

theorem second_ends (hx : Rep V x i X c) (hy : Rep V x j Y d) :
    uvOrderedCumulant μ ![X,Y] = ∫ z, testing x ![i,j] z * tensor μ V x z := by
  refine Eq.trans ?_ (h.center μ ![i,j] (by simp) ![c,d])
  congr 1
  funext n z
  fin_cases n
  · exact hx z
  · exact hy z

theorem third_ends (hx : Rep V x i X c) (hy : Rep V x j Y d) (hu : Rep V x k U e) :
    uvOrderedCumulant μ ![X,Y,U] = ∫ z, testing x ![i,j,k] z * tensor μ V x z := by
  refine Eq.trans ?_ (h.center μ ![i,j,k] (by simp) ![c,d,e])
  congr 1
  funext n z
  fin_cases n
  · exact hx z
  · exact hy z
  · exact hu z

theorem fourth_ends (hx : Rep V x i X c) (hy : Rep V x j Y d) (hu : Rep V x k U e)
    (ht : Rep V x l T f) :
    uvOrderedCumulant μ ![X,Y,U,T] = ∫ z, testing x ![i,j,k,l] z * tensor μ V x z := by
  refine Eq.trans ?_ (h.center μ ![i,j,k,l] (by simp) ![c,d,e,f])
  congr 1
  funext n z
  fin_cases n
  · exact hx z
  · exact hy z
  · exact hu z
  · exact ht z

end Inputs
end Critical.Shield.Alarm.Mass.Force
