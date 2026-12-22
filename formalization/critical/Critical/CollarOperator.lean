import Critical.CollarPair

/-! Promotion of the localized estimates to a uniform operator bound.
The cut-off reference solution may depend on the input. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
variable {A' B' : Readout.Hamiltonian} {R' S' : UnitTorusOperator}

def cost (C x y : ℝ) :=
  factor C (factor C x) + factor C (factor C y)

theorem cost_nonneg (hc : 0 ≤ C) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ cost C x y := by unfold cost factor; positivity

def Sources (d : Zone B P t C) (d' : Zone B' P t C)
    (A A' : Readout.Hamiltonian) (L : ℝ) : Prop :=
  ∀ f : UnitTorusL2, ∃ u : UnitTorusDomain, A u = A' u ∧
    d.Source (f-A u) (L*‖f‖) ∧ d'.Source (f-A' u) (L*‖f‖)

private theorem operator {F : UnitTorusOperator} (ht : 0 < t) (hl : 0 ≤ L)
    (hf : ∀ f k : UnitTorusL2, t*‖⟪k,F f⟫_ℂ‖ ≤ L*‖f‖*‖k‖) :
    ‖F‖ ≤ L/t := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  rcases (norm_nonneg (F f)).eq_or_lt with he|he
  · rw [← he]; positivity
  apply le_of_mul_le_mul_right _ he
  apply le_of_mul_le_mul_left _ ht
  have hh := hf f (F f)
  rw [inner_self_eq_norm_sq_to_K,norm_pow,
    RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),sq] at hh
  exact hh.trans_eq (by field_simp)

theorem op (d : Zone A P t C) (e : Zone B P t C)
    (d' : Zone A' P t C) (e' : Zone B' P t C)
    (ht : 0 < t) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (h : Dual A B) (h' : Dual A' B')
    (ha : IsDomainInverse A R) (hb : IsDomainInverse B S)
    (ha' : IsDomainInverse A' R') (hb' : IsDomainInverse B' S')
    (hd : d.cut = e.cut) (hd' : d'.cut = e'.cut)
    (hf : Sources e e' A A' L) (hk : Sources d d' B B' L) :
    ‖R'-R‖ ≤ L^2*cost C (localNorm P R' t) (localNorm P R t)/t := by
  refine operator ht (mul_nonneg (sq_nonneg _) (cost_nonneg hc (norm_nonneg _) (norm_nonneg _))) ?_
  intro f k
  obtain ⟨u,hu,h₁,h₂⟩ := hf f
  obtain ⟨v,hv,h₃,h₄⟩ := hk k
  refine (pair d e d' e' ht hc (by positivity) (by positivity) h h'
    ha hb ha' hb' u v hu hv hd h₁ h₃ hd' h₂ h₄).trans_eq ?_
  unfold cost
  ring

end Critical.Collar
