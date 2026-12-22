import Critical.AlarmEndFirst

/-! Evaluation of the third- and fourth-order projections. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest
open scoped FixedMass ComplexConjugate InnerProductSpace Classical
local instance endHigherFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {Z : Type} [MeasurableSpace Z] {V D : Z → UnitTorusOperator}
  {a : RealAxis.HeatSymbol} {μ : Measure Z} [IsProbabilityMeasure μ]
  {κ x b R M E T F : ℝ}

namespace EndpointBounds
variable (d : EndpointBounds μ V x b R M E T F κ) (h : Inputs V D a x)
include d h

theorem edgeCol (p q r s : UnitTorus) :
    ‖uvOrderedCumulant μ ![entry V x p r,col V x s,conj ∘ probe μ V x q]‖ ≤
      T * (fork κ (Real.exp x) p q r / (Real.exp x)^10) := by
  have hn : pins (![(some p,some r),(some s,none),(none,some q)] : Fin 3 → Node) = 4 := by
    norm_num [pins,Fintype.sum_prod_type,Fin.sum_univ_succ,Fintype.sum_bool,endpoint]
  have he := d.third h (h.entry_rep p r) (col_rep V x s) (h.conj_rep μ q)
    (m := 10) (α := dist p r + dist p q) (Pins.three (i := (0,false)) (j := (2,true)) (l := (0,true)) rfl rfl rfl)
    (by rw [hn]) (by rw [hn])
  rw [tariff_three] at he
  exact he

theorem edgeMarked (p q r : UnitTorus) :
    ‖uvOrderedCumulant μ ![entry V x p r,mark μ V,conj ∘ probe μ V x q]‖ ≤
      T * (fork κ (Real.exp x) p q r / (Real.exp x)^6) := by
  have hn : pins (![(some p,some r),(none,none),(none,some q)] : Fin 3 → Node) = 3 := by
    norm_num [pins,Fintype.sum_prod_type,Fin.sum_univ_succ,Fintype.sum_bool,endpoint]
  have he := d.third h (h.entry_rep p r) (h.mark_rep μ) (h.conj_rep μ q)
    (m := 6) (α := dist p r + dist p q) (Pins.three (i := (0,false)) (j := (2,true)) (l := (0,true)) rfl rfl rfl)
    (by rw [hn]; decide) (by rw [hn])
  rw [tariff_three] at he
  exact he

theorem colMarked (q s : UnitTorus) :
    ‖uvOrderedCumulant μ ![col V x s,mark μ V,conj ∘ probe μ V x q]‖ ≤
      T * (arm κ (Real.exp x) s q / (Real.exp x)^2) := by
  have hn : pins (![(some s,none),(none,none),(none,some q)] : Fin 3 → Node) = 2 := by
    norm_num [pins,Fintype.sum_prod_type,Fin.sum_univ_succ,Fintype.sum_bool,endpoint]
  have he := d.third h (col_rep V x s) (h.mark_rep μ) (h.conj_rep μ q)
    (m := 2) (α := dist s q) (Pins.two (i := (0,false)) (j := (2,true)) rfl rfl)
    (by rw [hn]; decide) (by rw [hn])
  exact he

theorem colBoth (p q s : UnitTorus) :
    ‖uvOrderedCumulant μ ![col V x s,probe μ V x p,conj ∘ probe μ V x q]‖ ≤
      T * (fork κ (Real.exp x) p q s / (Real.exp x)^6) := by
  have hn : pins (![(some s,none),(some p,none),(none,some q)] : Fin 3 → Node) = 3 := by
    norm_num [pins,Fintype.sum_prod_type,Fin.sum_univ_succ,Fintype.sum_bool,endpoint]
  have he := d.third h (col_rep V x s) (probe_rep μ V x p) (h.conj_rep μ q)
    (m := 6) (α := dist p s + dist p q) (Pins.three (i := (1,false)) (j := (2,true)) (l := (0,false)) rfl rfl rfl)
    (by rw [hn]; decide) (by rw [hn])
  rw [tariff_three] at he
  exact he

theorem rowBoth (p q r : UnitTorus) :
    ‖uvOrderedCumulant μ ![row V x r,probe μ V x p,conj ∘ probe μ V x q]‖ ≤
      T * (fork κ (Real.exp x) p q r / (Real.exp x)^6) := by
  have hn : pins (![(none,some r),(some p,none),(none,some q)] : Fin 3 → Node) = 3 := by
    norm_num [pins,Fintype.sum_prod_type,Fin.sum_univ_succ,Fintype.sum_bool,endpoint]
  have he := d.third h (h.row_rep r) (probe_rep μ V x p) (h.conj_rep μ q)
    (m := 6) (α := dist p r + dist p q) (Pins.three (i := (1,false)) (j := (2,true)) (l := (0,true)) rfl rfl rfl)
    (by rw [hn]; decide) (by rw [hn])
  rw [tariff_three] at he
  exact he

theorem edgeFour (p q r s : UnitTorus) :
    ‖uvOrderedCumulant μ ![entry V x p r,col V x s,mark μ V,conj ∘ probe μ V x q]‖ ≤
      F * (fork κ (Real.exp x) p q r / (Real.exp x)^8) := by
  have hn : pins (![(some p,some r),(some s,none),(none,none),(none,some q)] : Fin 4 → Node) = 4 := by
    norm_num [pins,Fintype.sum_prod_type,Fin.sum_univ_succ,Fintype.sum_bool,endpoint]
  have he := d.fourth h (h.entry_rep p r) (col_rep V x s) (h.mark_rep μ) (h.conj_rep μ q)
    (m := 8) (α := dist p r + dist p q) (Pins.three (i := (0,false)) (j := (3,true)) (l := (0,true)) rfl rfl rfl)
    (by rw [hn]) (by rw [hn])
  rw [tariff_three] at he
  exact he

theorem centerFour (p q r s : UnitTorus) :
    ‖uvOrderedCumulant μ ![row V x r,col V x s,probe μ V x p,conj ∘ probe μ V x q]‖ ≤
      F * (fork κ (Real.exp x) p q r / (Real.exp x)^8) := by
  have hn : pins (![(none,some r),(some s,none),(some p,none),(none,some q)] : Fin 4 → Node) = 4 := by
    norm_num [pins,Fintype.sum_prod_type,Fin.sum_univ_succ,Fintype.sum_bool,endpoint]
  have he := d.fourth h (h.row_rep r) (col_rep V x s) (probe_rep μ V x p) (h.conj_rep μ q)
    (m := 8) (α := dist p r + dist p q) (Pins.three (i := (2,false)) (j := (3,true)) (l := (0,true)) rfl rfl rfl)
    (by rw [hn]) (by rw [hn])
  rw [tariff_three] at he
  exact he

theorem arity : Arity μ V x b R M E T F κ :=
  ⟨d.meanEntry h,
    d.meanRow h,
    d.meanCol h,
    d.edgeMark h,
    d.edgeProbe h,
    d.colMark h,
    d.colProbe h,
    d.colConj h,
    d.rowProbe h,
    d.rowConj h,
    d.edgeCol h,
    d.edgeMarked h,
    d.colMarked h,
    d.colBoth h,
    d.rowBoth h,
    d.edgeFour h,
    d.centerFour h⟩

end EndpointBounds
end Critical.Shield.Alarm.Mass.Force
