import Critical.CubeLift

/-! The finite-dimensional space is fixed for the whole frequency
band. Monomials use the lifted coordinates relative to the cell center. -/
noncomputable section
namespace Critical.Cube
open PAM4D FixedMass MeasureTheory ShortTest Modes Seed Readout Filter
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

abbrev Powers (m : ℕ) := Fin 4 → Fin m

variable (z : UnitTorus) {m : ℕ}

def monomial (p : Powers m) (x : UnitTorus) : ℂ :=
  ∏ i, (liftAt z x i : ℂ)^(p i).val

theorem mem (p : Powers m) : MemLp (monomial z p) 2 volume := by
  have hm : Measurable (monomial z p) :=
    Finset.measurable_prod _ fun i _ =>
      (Complex.measurable_ofReal.comp ((measurable_pi_apply i).comp (lift_measurable z))).pow_const _
  refine MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall fun x => ?_)
  rw [monomial,norm_prod]
  apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
  intro i _
  rw [norm_pow,Complex.norm_real]
  exact pow_le_one₀ (norm_nonneg _) (lift_bound z x i)

def vector (p : Powers m) : UnitTorusL2 := (mem z p).toLp _

theorem combination (c : Powers m → ℂ) (s : Finset (Powers m)) :
    ∀ᵐ x ∂(volume : Measure UnitTorus), (∑ p ∈ s, c p • vector z p : UnitTorusL2) x =
      ∑ p ∈ s, c p * monomial z p x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 volume
  | @insert p s hp ih =>
    rw [Finset.sum_insert hp]
    filter_upwards [ih,Lp.coeFn_add (c p • vector z p) (∑ q ∈ s, c q • vector z q),
      Lp.coeFn_smul (c p) (vector z p),(mem z p).coeFn_toLp] with x hi ha hs hv
    change vector z p x = monomial z p x at hv
    rw [ha,Pi.add_apply,hi,hs,Pi.smul_apply,hv,smul_eq_mul,Finset.sum_insert hp]

def space (T : UnitTorusOperator) (m : ℕ) :=
  Submodule.span ℂ (Set.range (fun p : Powers m => T (vector z p)))

instance finite (T : UnitTorusOperator) (m : ℕ) :
    FiniteDimensional ℂ (space z T m) := by
  unfold space
  exact Module.Finite.span_of_finite ℂ (Set.finite_range _)

theorem rank (T : UnitTorusOperator) (m : ℕ) :
    (Module.finrank ℂ (space z T m):ℝ) ≤ (m:ℝ)^4 := by
  classical
  have h := finrank_range_le_card (R := ℂ) (fun p : Powers m => T (vector z p))
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at h
  exact_mod_cast h

theorem belongs (T : UnitTorusOperator) (c : Powers m → ℂ) :
    T (∑ p, c p • vector z p) ∈ space z T m := by
  simp only [map_sum,map_smul]
  exact Submodule.sum_mem _ fun p _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self p))

end Critical.Cube
