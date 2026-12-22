import Critical.CollarComparison
import Critical.CubeAnchor

/-! Payment of a trace-norm anchor by an operator-norm mean.
Only the insertion rank occurs in the coefficient. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
variable {Z : Type} [MeasurableSpace Z] (c : Sample Z) (ω : Z)

private theorem square_nonneg (δ t : ℝ) (E : Set UnitTorus) :
    0 ≤ TraceOverlap.square E (c.damped ω) (Real.sqrt (t/2)) (c.basis ω)
      (Seed.low c ω δ t) := by
  refine Finset.sum_nonneg fun j _ => add_nonneg ?_ (mul_nonneg (by positivity) ?_)
  · exact integral_nonneg fun _ => sq_nonneg _
  · exact integral_nonneg fun _ => sq_nonneg _

theorem payment {E : Set UnitTorus} {δ h ε X Y m A : ℝ}
    (ht : 0 < t) (hh : 0 < h) (he : 0 ≤ ε) (hm : 0 ≤ m)
    (hy : h⁻¹*X ≤ Seed.weight E Y δ t c ω)
    (ha : 2*m*Y + 2*ε/(t/2)^2 ≤ A) :
    2/h*(m*X+h*ε) ≤ Seed.weight E A δ t c ω := by
  let V := TraceOverlap.square E (c.damped ω) (Real.sqrt (t/2)) (c.basis ω) (Seed.low c ω δ t)
  have hn := square_nonneg c ω δ t E
  have hw : (t/2)^2 ≤ V+Real.sqrt (t/2)^4 := by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt (by positivity)]
    exact le_add_of_nonneg_left hn
  have h₀ : 0 ≤ V+Real.sqrt (t/2)^4 := (sq_nonneg _).trans hw
  calc
    _ = 2*m*(h⁻¹*X)+2*ε := by field_simp; ring
    _ ≤ 2*m*(Y*(V+Real.sqrt (t/2)^4)) + (2*ε/(t/2)^2)*(V+Real.sqrt (t/2)^4) :=
      add_le_add (mul_le_mul_of_nonneg_left hy (by positivity))
        ((le_of_eq (div_mul_cancel₀ _ (by positivity : (t/2)^2 ≠ 0)).symm).trans
          (mul_le_mul_of_nonneg_left hw (by positivity)))
    _ = (2*m*Y+2*ε/(t/2)^2)*(V+Real.sqrt (t/2)^4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ha h₀

theorem anchor {E : Set UnitTorus} {δ h ε Y m A : ℝ} (J : ℝ → ℝ) (z : ℝ)
    (F : ℝ → UnitTorusOperator) (hf : Continuous F)
    (ht : 0 < t) (hh : 0 < h) (he : 0 ≤ ε) (hm : 0 ≤ m)
    (hy : h⁻¹*(∫ u in Set.Ioc (0:ℝ) h, ‖F u‖) ≤ Seed.weight E Y δ t c ω)
    (ha : 2*m*Y + 2*ε/(t/2)^2 ≤ A)
    (hr : ∀ u ∈ Set.Ioc (0:ℝ) h, Nonempty (RankCost (J (z+u)) m ‖F u‖ ε)) :
    Nonempty (Anchor J z h (Seed.weight E A δ t c ω)) := by
  refine ⟨⟨m,fun u => ‖F u‖,ε,hf.norm.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self,
    ?_,payment c ω ht hh he hm hy ha⟩⟩
  exact (ae_restrict_mem measurableSet_Ioc).mono hr

end Critical.Collar
