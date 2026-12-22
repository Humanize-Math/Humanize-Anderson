import Critical.CollarCap

/-! No positive power of the dimension of the low subspace occurs
in either bound. The common constant pays also for the local forcing. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
variable {Z : Type} [MeasurableSpace Z] (d : Sample Z) (ω : Z)

theorem fee_sq (δ t : ℝ) (E : Set UnitTorus) :
    fee d ω δ t E ^ 2 = Seed.weight E (1+(2/(5*δ))^2) δ t d ω :=
  Real.sq_sqrt (Seed.weight_nonneg E (by positivity) δ t d ω)

theorem fee_lower (δ : ℝ) (ht : 0 < t) (E : Set UnitTorus) :
    t/2 ≤ fee d ω δ t E := by
  let Q := TraceOverlap.square E (d.damped ω) (Real.sqrt (t/2)) (d.basis ω)
    (Seed.low d ω δ t)
  have hn : 0 ≤ Q := by
    refine Finset.sum_nonneg fun j _ => add_nonneg ?_ (mul_nonneg (by positivity) ?_)
    · exact integral_nonneg fun _ => sq_nonneg _
    · exact integral_nonneg fun _ => sq_nonneg _
  unfold fee
  apply (Real.le_sqrt (by positivity) (Seed.weight_nonneg _ (by positivity) _ _ _ _)).mpr
  rw [Seed.weight,show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt (by positivity)]
  exact (le_add_of_nonneg_left hn).trans (le_mul_of_one_le_left
    (add_nonneg hn (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _)))

theorem two_signs {E : Set UnitTorus} {δ : ℝ} (hd : 0 < δ) (ht : 0 < t)
    (hp : ‖P‖ ≤ 1) (hm : ∀ u, ‖P u‖^2 ≤ TraceOverlap.mass E u) :
    ‖P*d.damped ω‖ ≤ fee d ω δ t E ∧
    ‖P*(d.damped ω).adjoint‖ ≤ fee d ω δ t E :=
  ⟨measured d ω hd ht hp hm (a := coeff d ω) (fun _ => rfl) (d.diag ω),
    measured d ω hd ht hp hm (a := fun j => conj (coeff d ω j))
      (fun _ => Complex.norm_conj _) (reverse_mode d ω)⟩

end Critical.Collar
