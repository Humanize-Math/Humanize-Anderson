import Critical.AlarmMassGreen
import Critical.AlarmMassProfile
import FixedMass.EffectiveFlow

/-! The screened inverse on a retained arc is the analytic resolvent of
the frozen signed potential. This also fixes the sign convention for
the derivative with two unmarked slots. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

namespace Mass

theorem frozen {A B : Hamiltonian} {R K U : UnitTorusOperator}
    (hk : IsDomainInverse B K) (hr : IsDomainInverse A R)
    (hu : ∀ u, A u = B u + U (u:UnitTorusL2)) :
    IsUnit (1 - (-U)*K) ∧ effectivePotential K (-U) = -U + U*R*U := by
  have h₁ := inverse_step (H := U) hk hr hu
  have h₂ : K-R = R*U*K := by
    have hh := inverse_step (H := -U) hr hk (fun u => by
      rw [hu,ContinuousLinearMap.neg_apply,add_neg_cancel_right])
    rw [mul_neg,neg_mul] at hh
    exact (neg_sub _ _).symm.trans ((congrArg Neg.neg hh).trans (neg_neg _))
  have hl : (1 - (-U)*K)*(1-U*R) = 1 := by
    have ht := congrArg (fun x => U*x) h₁
    simp only [mul_sub,mul_assoc] at ht
    rw [neg_mul,sub_neg_eq_add,add_mul,one_mul,mul_sub,mul_one,mul_assoc,← ht]
    abel
  have hh : (1-U*R)*(1 - (-U)*K) = 1 := by
    have ht := congrArg (fun x => U*x) h₂
    simp only [mul_sub,mul_assoc] at ht
    rw [neg_mul,sub_neg_eq_add,mul_add,mul_one,sub_mul,one_mul,mul_assoc,← ht]
    abel
  have hm : IsUnit (1 - (-U)*K) := ⟨⟨_,_,hl,hh⟩,rfl⟩
  have hi : Ring.inverse (1 - (-U)*K) = 1-U*R := by
    calc
      _ = Ring.inverse (1 - (-U)*K) * ((1 - (-U)*K)*(1-U*R)) := by rw [hl,mul_one]
      _ = _ := by rw [← mul_assoc,Ring.inverse_mul_cancel _ hm,one_mul]
  refine ⟨hm,?_⟩
  rw [effectivePotential,hi,sub_mul,one_mul,mul_neg,sub_neg_eq_add]

end Mass

namespace Visit.Retained
open Mass

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) {j : ℕ}

def analytic (j : ℕ) (x : ℝ) (z : Z) :=
  effectivePotential (green v.p.a (radiusTime x)) (-(v.p.pre j).V z)

theorem frozen_field (h : Regular v.p) (hj : j ≤ r.k)
    (hd : (v.p.pre j).ref.D = v.p.a.D)
    {x : ℝ} (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (z : Z) :
    IsUnit (1 - (-(v.p.pre j).V z)*green v.p.a (radiusTime x)) ∧
    analytic (v := v) j x z = r.field j x z := by
  obtain ⟨a⟩ := r.exists_field h hj hx z
  have hk : IsDomainInverse v.p.a.D (v.p.pre j).ref.G := by
    rw [← hd]
    exact (v.p.pre j).ref.inv
  have hh := r.field_eq j x z
  rw [min_eq_left hj] at hh
  rw [hh a]
  apply Mass.frozen (Mass.inverse v.p.a hk (t := radiusTime x)) a.eqn
  intro u
  change (v.p.pre j).ref.D u + (v.p.pre j).V z (u:UnitTorusL2) +
      Screen.corr v.p.a (radiusTime x) (u:UnitTorusL2) =
    v.p.a.D u + Screen.corr v.p.a (radiusTime x) (u:UnitTorusL2) +
      (v.p.pre j).V z (u:UnitTorusL2)
  rw [hd,add_right_comm]

def velocity (j : ℕ) (x : ℝ) (z : Z) :=
  r.field j x z * connector v.p.a x * r.field j x z

theorem analytic_deriv (h : Regular v.p) (hj : j ≤ r.k)
    (hd : (v.p.pre j).ref.D = v.p.a.D)
    {x : ℝ} (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (z : Z) :
    HasDerivAt (fun t => analytic (v := v) j t z) (r.velocity j x z) x := by
  obtain ⟨hu,he⟩ := r.frozen_field h hj hd hx z
  rw [velocity,← he]
  exact effective_potential_derivative (deriv_green v.p.a x) hu

theorem field_cont (h : Regular v.p) (hj : j ≤ r.k)
    (hd : (v.p.pre j).ref.D = v.p.a.D) (z : Z) :
    ContinuousOn (fun t => r.field j t z) (Icc (r.logRadius j) (r.logRadius (j+1))) := by
  have hc : ContinuousOn (fun t => analytic (v := v) j t z)
      (Icc (r.logRadius j) (r.logRadius (j+1))) :=
    HasDerivAt.continuousOn (fun x hx => r.analytic_deriv h hj hd hx z)
  exact hc.congr (fun _ hx => (r.frozen_field h hj hd hx z).2.symm)

theorem velocity_cont (h : Regular v.p) (hj : j ≤ r.k)
    (hd : (v.p.pre j).ref.D = v.p.a.D) (z : Z) :
    ContinuousOn (fun t => r.velocity j t z) (Icc (r.logRadius j) (r.logRadius (j+1))) := by
  have hh := r.field_cont h hj hd z
  exact (hh.mul (continuous_connector _).continuousOn).mul hh

theorem field_deriv (h : Regular v.p) (hj : j ≤ r.k)
    (hd : (v.p.pre j).ref.D = v.p.a.D)
    {x : ℝ} (hx : x ∈ Ioo (r.logRadius j) (r.logRadius (j+1))) (z : Z) :
    HasDerivAt (fun t => r.field j t z) (r.velocity j x z) x := by
  apply (r.analytic_deriv h hj hd (Ioo_subset_Icc_self hx) z).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with t ht
  exact (r.frozen_field h hj hd ht z).2.symm

end Visit.Retained
end Critical.Shield.Alarm
