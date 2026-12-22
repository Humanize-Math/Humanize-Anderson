import Critical.ContactBridgePair
import Critical.ContactQuarterAdjust

/-! The dual bound needs no new derivative estimate. Self-adjointness
exchanges the two opposite exponential weights. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

theorem dual_estimate {T : UnitTorusOperator} {C : ℝ} {ψ : C(UnitTorus,ℝ)}
    (hC : 0 ≤ C) (hs : ∀ u v, ⟪T u,v⟫_ℂ = ⟪u,T v⟫_ℂ)
    (ht : ∀ u, ‖Decay.weight ψ (T u)‖ ≤ C*‖Decay.weight ψ u‖)
    (u : UnitTorusL2) :
    ‖Decay.weight (-ψ) (T u)‖ ≤ C*‖Decay.weight (-ψ) u‖ := by
  let v := Decay.weight (-ψ) (T u)
  have he : Decay.weight ψ (Decay.weight (-ψ) v) = v := by
    apply Lp.ext
    filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight ψ)
      (Decay.weight (-ψ) v),torusMultiplication_coe (unitTorusExponentialWeight (-ψ)) v]
        with z hz ht'
    rw [Decay.weight,hz,Decay.weight,ht',← mul_assoc]
    change (Real.exp (ψ z):ℂ) * (Real.exp (-(ψ z)):ℂ) * v z = v z
    rw [← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]
  have hi := (inner_weight ψ u (T (Decay.weight (-ψ) v))).trans
    (mul_le_mul_of_nonneg_left (ht _) (norm_nonneg _))
  rw [he,← hs,weight_sym,show Decay.weight (-ψ) (T u) = v from rfl,← inner_self_re_eq_norm,
    inner_self_eq_norm_sq,sq,← mul_assoc,mul_comm _ C] at hi
  rcases (norm_nonneg v).eq_or_lt with hz|hz
  · exact hz.symm.trans_le (mul_nonneg hC (norm_nonneg _))
  exact le_of_mul_le_mul_right hi hz

end Critical.Trajectory.FirstContact.Contact
