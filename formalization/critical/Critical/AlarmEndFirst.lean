import Critical.AlarmEndBounds
import Critical.AlarmForceArity

/-! Evaluation of the first- and second-order projections. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest
open scoped FixedMass ComplexConjugate InnerProductSpace Classical
local instance endFirstFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {Z : Type} [MeasurableSpace Z] {V D : Z → UnitTorusOperator}
  {a : RealAxis.HeatSymbol} {μ : Measure Z} [IsProbabilityMeasure μ]
  {κ x b R M E T F : ℝ}

theorem bare_symmetry (x : ℝ) (p q : UnitTorus) : bare x p q = bare x q p := by
  rw [← pin_pair,← pin_pair]
  exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)

namespace EndpointBounds
variable (d : EndpointBounds μ V x b R M E T F κ) (h : Inputs V D a x)
include d h

theorem meanEntry (p r : UnitTorus) :
    ‖∫ z, entry V x p r z ∂μ‖ ≤ R * (arm κ (Real.exp x) p r / (Real.exp x)^6) := by
  have hn : pins (![(some p,some r)] : Fin 1 → Node) = 2 := by
    norm_num [pins,Fintype.sum_prod_type,Fin.sum_univ_succ,Fintype.sum_bool,endpoint]
  have he := d.first h (h.entry_rep p r)
    (m := 6) (α := dist p r) (Pins.two (i := (0,false)) (j := (0,true)) rfl rfl)
    (by rw [hn]; decide) (by rw [hn])
  exact he

theorem meanRow (r : UnitTorus) :
    ‖∫ z, row V x r z ∂μ‖ ≤ R/(Real.exp x)^2 := by
  have hn : pins (![(none,some r)] : Fin 1 → Node) = 1 := by
    norm_num [pins,Fintype.sum_prod_type,Fin.sum_univ_succ,Fintype.sum_bool,endpoint]
  have he := d.first h (h.row_rep r)
    (m := 2) (α := 0) (Pins.one (i := (0,true)) rfl)
    (by rw [hn]; decide) (by rw [hn])
  rw [tariff_zero,mul_one_div] at he
  exact he

theorem meanCol (s : UnitTorus) :
    ‖∫ z, col V x s z ∂μ‖ ≤ R/(Real.exp x)^2 := by
  have hn : pins (![(some s,none)] : Fin 1 → Node) = 1 := by
    norm_num [pins,Fintype.sum_prod_type,Fin.sum_univ_succ,Fintype.sum_bool,endpoint]
  have he := d.first h (col_rep V x s)
    (m := 2) (α := 0) (Pins.one (i := (0,false)) rfl)
    (by rw [hn]; decide) (by rw [hn])
  rw [tariff_zero,mul_one_div] at he
  exact he

theorem edgeMark (p r : UnitTorus) :
    Approx (uvOrderedCumulant μ ![entry V x p r,mark μ V])
    (ideal x b p r) M E (arm κ (Real.exp x) p r / (Real.exp x)^4) := by
  have hn : pins (![(some p,some r),(none,none)] : Fin 2 → Node) = 2 := by
    norm_num [pins,Fintype.sum_prod_type,Fin.sum_univ_succ,Fintype.sum_bool,endpoint]
  have he := d.second h (h.entry_rep p r) (h.mark_rep μ)
    (m := 4) (α := dist p r) (Pins.two (i := (0,false)) (j := (0,true)) rfl rfl)
    (by rw [hn]; decide) (by rw [hn])
  simp only [glued_pair,leg_free,one_mul,mul_one,pin_pair,tariff_pair] at he
  exact he

theorem edgeProbe (p q r : UnitTorus) :
    Approx (uvOrderedCumulant μ ![entry V x p r,conj ∘ probe μ V x q])
    (joint x b p q r) M E (fork κ (Real.exp x) p q r / (Real.exp x)^8) := by
  have hn : pins (![(some p,some r),(none,some q)] : Fin 2 → Node) = 3 := by
    norm_num [pins,Fintype.sum_prod_type,Fin.sum_univ_succ,Fintype.sum_bool,endpoint]
  have he := d.second h (h.entry_rep p r) (h.conj_rep μ q)
    (m := 8) (α := dist p r + dist p q) (Pins.three (i := (0,false)) (j := (1,true)) (l := (0,true)) rfl rfl rfl)
    (by rw [hn]; decide) (by rw [hn])
  simp only [glued_pair,leg_free,one_mul,mul_one,pin_joint,tariff_three] at he
  exact he

theorem colMark (s : UnitTorus) :
    Approx (uvOrderedCumulant μ ![col V x s,mark μ V]) b M E 1 := by
  have hn : pins (![(some s,none),(none,none)] : Fin 2 → Node) = 1 := by
    norm_num [pins,Fintype.sum_prod_type,Fin.sum_univ_succ,Fintype.sum_bool,endpoint]
  have he := d.second h (col_rep V x s) (h.mark_rep μ)
    (m := 0) (α := 0) (Pins.one (i := (0,false)) rfl)
    (by rw [hn]; decide) (by rw [hn])
  simp only [glued_pair,leg_free,one_mul,mul_one,pin_mass,tariff_zero,pow_zero,div_one] at he
  exact he

theorem colProbe (p s : UnitTorus) :
    Approx (uvOrderedCumulant μ ![col V x s,probe μ V x p])
    (ideal x b s p) M E (arm κ (Real.exp x) s p / (Real.exp x)^4) := by
  have hn : pins (![(some s,none),(some p,none)] : Fin 2 → Node) = 2 := by
    norm_num [pins,Fintype.sum_prod_type,Fin.sum_univ_succ,Fintype.sum_bool,endpoint]
  have he := d.second h (col_rep V x s) (probe_rep μ V x p)
    (m := 4) (α := dist s p) (Pins.two (i := (0,false)) (j := (1,false)) rfl rfl)
    (by rw [hn]; decide) (by rw [hn])
  simp only [glued_pair,leg_free,one_mul,mul_one,pin_pair,tariff_pair] at he
  exact he

theorem colConj (q s : UnitTorus) :
    Approx (uvOrderedCumulant μ ![col V x s,conj ∘ probe μ V x q])
    (ideal x b s q) M E (arm κ (Real.exp x) s q / (Real.exp x)^4) := by
  have hn : pins (![(some s,none),(none,some q)] : Fin 2 → Node) = 2 := by
    norm_num [pins,Fintype.sum_prod_type,Fin.sum_univ_succ,Fintype.sum_bool,endpoint]
  have he := d.second h (col_rep V x s) (h.conj_rep μ q)
    (m := 4) (α := dist s q) (Pins.two (i := (0,false)) (j := (1,true)) rfl rfl)
    (by rw [hn]; decide) (by rw [hn])
  simp only [glued_pair,leg_free,one_mul,mul_one,pin_pair,tariff_pair] at he
  exact he

theorem rowProbe (p r : UnitTorus) :
    Approx (uvOrderedCumulant μ ![row V x r,probe μ V x p])
    (ideal x b p r) M E (arm κ (Real.exp x) p r / (Real.exp x)^4) := by
  have hn : pins (![(none,some r),(some p,none)] : Fin 2 → Node) = 2 := by
    norm_num [pins,Fintype.sum_prod_type,Fin.sum_univ_succ,Fintype.sum_bool,endpoint]
  have he := d.second h (h.row_rep r) (probe_rep μ V x p)
    (m := 4) (α := dist p r) (Pins.two (i := (1,false)) (j := (0,true)) rfl rfl)
    (by rw [hn]; decide) (by rw [hn])
  simp only [glued_pair,leg_free,one_mul,mul_one,pin_pair,tariff_pair] at he
  rw [bare_symmetry x r p] at he
  exact he

theorem rowConj (q r : UnitTorus) :
    Approx (uvOrderedCumulant μ ![row V x r,conj ∘ probe μ V x q])
    (ideal x b q r) M E (arm κ (Real.exp x) q r / (Real.exp x)^4) := by
  have hn : pins (![(none,some r),(none,some q)] : Fin 2 → Node) = 2 := by
    norm_num [pins,Fintype.sum_prod_type,Fin.sum_univ_succ,Fintype.sum_bool,endpoint]
  have he := d.second h (h.row_rep r) (h.conj_rep μ q)
    (m := 4) (α := dist q r) (Pins.two (i := (1,true)) (j := (0,true)) rfl rfl)
    (by rw [hn]; decide) (by rw [hn])
  simp only [glued_pair,leg_free,one_mul,mul_one,pin_pair,tariff_pair] at he
  rw [bare_symmetry x r q] at he
  exact he

end EndpointBounds
end Critical.Shield.Alarm.Mass.Force
