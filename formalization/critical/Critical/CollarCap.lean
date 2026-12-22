import Critical.CollarSpectral

/-! The refreshed weight controls each of the two damped reference
operators, with exactly the same low-mode sum. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open Seed
variable {Z : Type} [MeasurableSpace Z] (d : Sample Z) (ω : Z)

def coeff (j : ℕ) := ((d.energy ω j:ℂ)-Complex.I)⁻¹

theorem reverse_mode (j : ℕ) :
    (d.damped ω).adjoint (d.basis ω j) = conj (coeff d ω j) • d.basis ω j := by
  apply (d.basis ω).repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    ContinuousLinearMap.adjoint_inner_right,d.diag,inner_smul_left,inner_smul_right]
  by_cases hi : i = j
  · subst i; rfl
  · rw [(d.basis ω).orthonormal.2 hi,mul_zero,mul_zero]

theorem high {δ : ℝ} (hd : 0 < δ) (ht : 0 < t)
    (j : ℕ) (hj : j ∉ low d ω δ t) : ‖coeff d ω j‖ ≤ t/(5*δ) := by
  have he := lt_of_not_ge (mt (mem_low d ω δ ht j).mpr hj)
  have hc : 5*δ/t ≤ ‖(d.energy ω j:ℂ)-Complex.I‖ :=
    ((div_lt_iff₀ ht).mpr he).le.trans
      ((le_of_eq (by simp : d.energy ω j = ((d.energy ω j:ℂ)-Complex.I).re)).trans
        (Complex.re_le_norm _))
  rw [coeff,norm_inv,← inv_div]
  exact inv_anti₀ (by positivity) hc

def fee (δ t : ℝ) (E : Set UnitTorus) :=
  Real.sqrt (Seed.weight E (1+(2/(5*δ))^2) δ t d ω)

theorem measured {E : Set UnitTorus} {δ : ℝ} (hd : 0 < δ) (ht : 0 < t)
    (hp : ‖P‖ ≤ 1) (hm : ∀ u, ‖P u‖^2 ≤ TraceOverlap.mass E u)
    {a : ℕ → ℂ} (ha : ∀ j, ‖a j‖ = ‖coeff d ω j‖)
    (hr : ∀ j, R (d.basis ω j) = a j • d.basis ω j) :
    ‖P*R‖ ≤ fee d ω δ t E := by
  refine (sup (d.basis ω) (low d ω δ t) a hp hr
    (fun j hj => (ha j).le.trans (high d ω hd ht j hj))).trans (Real.sqrt_le_sqrt ?_)
  have hz : (t/(5*δ))^2 = (2/(5*δ))^2*Real.sqrt (t/2)^4 := by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hsum : (∑ j ∈ low d ω δ t, ‖P (R (d.basis ω j))‖^2) ≤
      TraceOverlap.square E (d.damped ω) (Real.sqrt (t/2)) (d.basis ω) (low d ω δ t) := by
    refine Finset.sum_le_sum fun j _ => ?_
    apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity)
      ((sq_nonneg _).trans (hm (d.basis ω j))))
    refine le_trans ?_ (hm _)
    rw [hr,d.diag,map_smul,map_smul,norm_smul,norm_smul,ha]
    rfl
  unfold Seed.weight
  rw [hz,add_mul,one_mul,mul_add]
  have hn := (Finset.sum_nonneg (s := low d ω δ t)
    (f := fun j => ‖P (R (d.basis ω j))‖^2) (fun _ _ => sq_nonneg _)).trans hsum
  linarith only [hsum,pow_nonneg (Real.sqrt_nonneg (t/2)) 4,mul_nonneg (sq_nonneg (2/(5*δ))) hn]

end Critical.Collar
