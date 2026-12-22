import Critical.FastConnector
import Critical.AlarmMassPotential

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

section Algebra
variable {A : Type*} [Ring A] {X R S P Q : A}

theorem resolvent_unit (h : R-S = R*X*S) (h' : S-R = S*(-X)*R) :
    IsUnit (1 - (-R)*X) := by
  have hh : S*X*R = R-S := by
    rw [mul_neg,neg_mul] at h'
    exact (neg_neg _).symm.trans ((congrArg Neg.neg h'.symm).trans (neg_sub _ _))
  rw [neg_mul,sub_neg_eq_add]
  refine ⟨⟨1+R*X,1-S*X,?_,?_⟩,rfl⟩
  · rw [add_mul,one_mul,mul_sub,mul_one,← mul_assoc,← h,sub_mul]
    abel
  rw [sub_mul,one_mul,mul_add,mul_one,← mul_assoc,hh,sub_mul]
  abel

theorem response_relation (h : R-S = R*X*S) (h' : S-R = S*(-X)*R) :
    effectivePotential X (-R) = -S := by
  have he : (1 - (-R)*X)*(-S) = -R := by
    rw [neg_mul,sub_neg_eq_add,add_mul,one_mul,mul_neg,← h]
    abel
  rw [effectivePotential,← mul_one (-S)]
  calc
    _ = Ring.inverse (1 - (-R)*X)*((1 - (-R)*X)*(-S)) := by rw [he]
    _ = _ := by rw [← mul_assoc,Ring.inverse_mul_cancel _ (resolvent_unit h h'),one_mul,mul_one]

theorem restart_algebra (h' : S-R = S*(-X)*R)
    (he : P-Q = (P*X*S + R*X*Q)) :
    Q = (1-S*X)*P*(1-X*S) := by
  have hh : (1-S*X)*(1+R*X) = 1 := by
    have hu : S*X*R = R-S := by
      rw [mul_neg,neg_mul] at h'
      exact (neg_neg _).symm.trans ((congrArg Neg.neg h'.symm).trans (neg_sub _ _))
    rw [sub_mul,one_mul,mul_add,mul_one,← mul_assoc,hu,sub_mul]
    abel
  have hu : P*(1-X*S) = (1+R*X)*Q := by
    rw [mul_sub,mul_one,← mul_assoc,add_mul,one_mul]
    rw [sub_eq_iff_eq_add',← add_assoc,add_right_comm,← he,sub_add_cancel]
  rw [mul_assoc,hu,← mul_assoc,hh,one_mul]

end Algebra

variable {A : Hamiltonian} {L R P : ℝ → Op} {C : Op} {s : ℝ}

def addBounded (A : Hamiltonian) (V : Op) :=
  A + V.toLinearMap.comp UnitTorusDomain.subtype

theorem resolvent_sub {R S U V : Op} (h : IsDomainInverse (addBounded A U) R)
    (h' : IsDomainInverse (addBounded A V) S) :
    R-S = R*(V-U)*S := by
  apply inverse_step h h'
  intro u
  change A u + V (u:E₀) = (A u + U (u:E₀)) + (V-U) (u:E₀)
  rw [ContinuousLinearMap.sub_apply]
  abel

theorem response_deriv (h : ∀ᶠ u in 𝓝 s, IsDomainInverse (addBounded A (L u)) (R u))
    (hL : HasDerivAt L C s) :
    HasDerivAt R (-(R s*C*R s)) s := by
  have hs := h.self_of_nhds
  have he : ∀ᶠ u in 𝓝 s, effectivePotential (L u-L s) (-R s) = -R u := by
    filter_upwards [h] with u hu
    exact response_relation (resolvent_sub hs hu) (by rw [neg_sub]; exact resolvent_sub hu hs)
  have hc := (effective_potential_derivative (hL.sub_const (L s))
    (U := -R s) (by simp)).neg
  rw [he.self_of_nhds,neg_mul,mul_neg,neg_neg] at hc
  exact hc.congr_of_eventuallyEq (he.mono fun u hu => by simp only [hu,neg_neg])

theorem tangent_deriv (h : ∀ᶠ u in 𝓝 s, IsDomainInverse (addBounded A (L u)) (R u))
    (hL : HasDerivAt L C s)
    (hP : ∀ᶠ u in 𝓝 s, P u = (1-R u*(L u-L s))*P s*(1-(L u-L s)*R u)) :
    HasDerivAt P (-(R s*C*P s) - P s*C*R s) s := by
  have hr := response_deriv h hL
  have hd := hL.sub_const (L s)
  have hu := ((((hr.mul hd).const_sub 1).mul_const (P s)).mul
    ((hd.mul hr).const_sub 1)).congr_of_eventuallyEq hP
  simpa only [sub_self,mul_zero,zero_mul,sub_zero,add_zero,zero_add,mul_one,one_mul,
    neg_mul,mul_neg,neg_zero,sub_eq_add_neg,mul_assoc] using hu

end Critical.LinearFlow.Meter

