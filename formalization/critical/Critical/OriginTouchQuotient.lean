import Critical.OriginTouchLimit

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchQuotientFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchQuotientTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Touch
open scoped ENNReal
variable (ψ : UnitTorusMollifier) {l s K : ℝ} {Λ : Ω → ℝ} 

section Algebra
variable {R : Type} [NormedRing R] {k u v d e a b : R} {n m : ℝ}

def polynomialStep (k u v d e a b : R) :=
  a-b + (a*k*v+u*k*a) - (a*k*e+u*k*b+b*k*v+d*k*a) +
      (a*k*v*k*v+u*k*a*k*v+u*k*u*k*a)

theorem step_eq {R : Type} [NormedRing R] [NormedAlgebra ℝ R] (k u v d e : R) (t : ℝ) :
    polynomialStep k u v d e (t • (v-u)) (t • (e-d)) =
      t • (Born.polynomial k v e-Born.polynomial k u d) := by
  simp only [polynomialStep,Born.polynomial,smul_mul_assoc,mul_smul_comm,
    sub_mul,mul_sub,smul_sub,smul_add]
  abel

theorem step_norm (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hk : ‖k‖ ≤ m) (hu : ‖u‖ ≤ m*n) (hv : ‖v‖ ≤ m*n)
    (hd : ‖d‖ ≤ m) (he : ‖e‖ ≤ m) (ha : ‖a‖ ≤ m*n) (hb : ‖b‖ ≤ m) :
    ‖polynomialStep k u v d e a b‖ ≤ 11*m^5*n^3 := by
  let Z := m^5*n^3
  have hn₀ := zero_le_one.trans hn
  have hm₀ := zero_le_one.trans hm
  have hl : m*n ≤ Z := mul_le_mul (le_self_pow₀ hm (by decide)) (le_self_pow₀ hn (by decide))
    hn₀ (by positivity)
  have hc : ‖a-b‖ ≤ Z+Z := (norm_sub_le _ _).trans
    (add_le_add (ha.trans hl) (hb.trans ((le_mul_of_one_le_right hm₀ hn).trans hl)))
  have ht {x y : R} (hx : ‖x‖ ≤ m*n) (hy : ‖y‖ ≤ m*n) :
      ‖x*k*y‖ ≤ m^3*n^2 := by
    refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hx hk (norm_nonneg _) (by positivity))) hy (norm_nonneg _) (by positivity)).trans_eq ?_)
    ring
  have ht' {x y : R} (hx : ‖x‖ ≤ m*n) (hy : ‖y‖ ≤ m*n) :
      ‖x*k*y‖ ≤ Z :=
    (ht hx hy).trans (mul_le_mul (pow_le_pow_right₀ hm (by decide))
      (pow_le_pow_right₀ hn (by decide)) (by positivity) (by positivity))
  have hs {x y z : R} (hx : ‖x‖ ≤ m*n) (hy : ‖y‖ ≤ m*n) (hz : ‖z‖ ≤ m*n) :
      ‖x*k*y*k*z‖ ≤ Z := by
    refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul (ht hx hy) hk (norm_nonneg _) (by positivity))) hz (norm_nonneg _) (by positivity)).trans_eq ?_)
    unfold Z;ring
  have ha' {a b : R} {c d : ℝ} (h : ‖a‖ ≤ c) (k : ‖b‖ ≤ d) :
      ‖a+b‖ ≤ c+d := (norm_add_le _ _).trans (add_le_add h k)
  have hh := le_mul_of_one_le_right hm₀ hn
  have h₁ := ha' hc (ha' (ht' ha hv) (ht' hu ha))
  have h₂ := ha' (ha' (ha' (ht' ha (he.trans hh)) (ht' hu (hb.trans hh)))
    (ht' (hb.trans hh) hv)) (ht' (hd.trans hh) ha)
  have h₃ := ha' (ha' (hs ha hv hv) (hs hu ha hv)) (hs hu hu ha)
  exact (ha' ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by unfold Z;ring)

theorem step_continuous (k u d : R) :
    Continuous (fun p : R × R × R × R => polynomialStep k u p.1 d p.2.1 p.2.2.1 p.2.2.2) := by
  unfold polynomialStep;fun_prop

end Algebra
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

