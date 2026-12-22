import Critical.AverageReference

/-! The two resolvent identities at the same real reference point.
Both products use the full unshifted correction, before projection. -/
noncomputable section
namespace Critical.LocalAverage
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {Ω : Type*} [MeasurableSpace Ω] (b : Sample Ω) (ω : Ω)
  (P : UnitTorusOperator) (A : RealAxis.HeatSymbol) {a σ t : ℝ}

def diff (P : UnitTorusOperator) (A : RealAxis.HeatSymbol) (a σ t : ℝ) (z : ℂ) :=
  Screen.corr A t + (Complex.I*σ) • (1:UnitTorusOperator) + (z*a) • (P.adjoint*P)

theorem identity (a σ t : ℝ) (z : ℂ) (u : UnitTorusDomain) :
    ref b ω A t u = pencil b ω P a σ z u + diff P A a σ t z (u:UnitTorusL2) := by
  simp only [ref,pencil,base,shift,diff,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.comp_apply,LinearMap.smul_apply,Submodule.subtype_apply,ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
    neg_smul,ContinuousLinearMap.neg_apply]
  abel

theorem steps (ha : 0 < a) (hs : 0 < σ) {z : ℂ} (hz : 0 ≤ z.im)
    {U : UnitTorusOperator} (h : IsDomainInverse (ref b ω A t) U) :
    let R := inverse b ω P a σ z
    let V := diff P A a σ t z
    R-U = U*V*R ∧ R-U = R*V*U := by
  have hi := (spec b ω P ha hs hz).1
  refine ⟨?_,inverse_step hi h (identity b ω P A a σ t z)⟩
  have hi' := inverse_step (H := -diff P A a σ t z) h hi (fun u => by
    rw [identity b ω P A a σ t z u,ContinuousLinearMap.neg_apply,add_neg_cancel_right])
  rwa [mul_neg,neg_mul,← neg_eq_iff_eq_neg,neg_sub] at hi'

end Critical.LocalAverage
