import Critical.FastEntry
import Critical.FastRestart

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

section Algebra
variable {A : Type*} [Ring A] {R S U V : A}

def transport (R U P : A) := (1-R*U)*P*(1-U*R)

theorem transport_trans (h : R-S = R*(V-U)*S) (h' : S-R = S*(U-V)*R)
    (P : A) : transport S V P = transport S (V-U) (transport R U P) := by
  have he : (1-S*(V-U))*(1-R*U) = 1-S*V := by
    have hu : S*(V-U)*R = R-S := by
      rw [← neg_sub V U,mul_neg,neg_mul] at h'
      exact (neg_neg _).symm.trans ((congrArg Neg.neg h'.symm).trans (neg_sub _ _))
    rw [sub_mul,one_mul,mul_sub,mul_one,← mul_assoc,hu,sub_mul,mul_sub]
    abel
  have he' : (1-U*R)*(1-(V-U)*S) = 1-V*S := by
    rw [mul_sub,mul_one,sub_mul,one_mul,mul_assoc U,← mul_assoc R,← h,
      mul_sub,sub_mul]
    abel
  rw [transport,transport,transport,← mul_assoc,← mul_assoc,he,mul_assoc _ (1-U*R),
    he']

end Algebra

variable {A : Hamiltonian} {L R : ℝ → Op} {C P U : Op} {s : ℝ}

theorem transport_symm {R : Op} (hR : Symmetric R) (hU : Symmetric U) (hP : Symmetric P) :
    Symmetric (transport R U P) := by
  have he : ∀ x y, ⟪(1-R*U) x,y⟫_ℂ = ⟪x,(1-U*R) y⟫_ℂ := by
    intro x y
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
      ContinuousLinearMap.mul_apply,inner_sub_left,inner_sub_right,hR _ _,hU _ _]
  have he' : ∀ x y, ⟪(1-U*R) x,y⟫_ℂ = ⟪x,(1-R*U) y⟫_ℂ := by
    intro x y
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
      ContinuousLinearMap.mul_apply,inner_sub_left,inner_sub_right,hR _ _,hU _ _]
  intro x y
  rw [transport,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,he,hP,he']

theorem transport_deriv
    (h : ∀ᶠ u in 𝓝 s, IsDomainInverse (addBounded A (L u)) (R u))
    (hL : HasDerivAt L C s) (U P : Op) :
    let T := fun u => transport (R u) (L u-U) P
    HasDerivAt T (-(R s*C*T s) - T s*C*R s) s := by
  refine tangent_deriv h hL ?_
  filter_upwards [h] with u hu
  have he := transport_trans (U := L s-U) (V := L u-U) (R := R s) (S := R u)
    (by rw [sub_sub_sub_cancel_right]; exact resolvent_sub h.self_of_nhds hu)
    (by rw [sub_sub_sub_cancel_right]; exact resolvent_sub hu h.self_of_nhds) P
  rw [sub_sub_sub_cancel_right] at he
  exact he

end Critical.LinearFlow.Meter

