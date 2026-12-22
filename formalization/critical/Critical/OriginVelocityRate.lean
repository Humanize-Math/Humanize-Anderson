import Critical.OriginVelocityScale

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovRate : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ}
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
variable {x a b : ℝ} {m n l : ℤ}


open Filter Topology Outer.Residual Shield.Alarm.Mass

variable {B J L κ σ ρ τ : ℝ}


variable {A β : ℝ}

def allowance (β A : ℝ) := Real.exp (β/1000*A)

theorem allowance_top (hb : 0 < β) : Tendsto (allowance β) atTop atTop :=
  Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (by positivity : 0 < β/1000))

theorem allowance_poly (hb : 0 < β) (C : ℝ) (n : ℕ) :
    ∀ᶠ A in atTop, C * A^n ≤ allowance β A := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑n:ℝ) (β/1000)
    (by positivity)).const_mul C
  rw [mul_zero] at he
  filter_upwards [he.eventually (ge_mem_nhds zero_lt_one)] with A ha
  change C*(A^(n:ℝ)*Real.exp (-(β/1000)*A)) ≤ 1 at ha
  rwa [Real.rpow_natCast,neg_mul,Real.exp_neg,← mul_assoc,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),one_mul] at ha

theorem allowance_length (hb : 0 < β) :
    ∀ᶠ A in atTop, Scale (allowance β A) 1 A := by
  filter_upwards [allowance_poly hb 1 1,(allowance_top hb).eventually (eventually_ge_atTop (2:ℝ)),
    eventually_ge_atTop (0:ℝ)] with A ha hh hl
  exact Scale.fixed hh hl (by simpa using ha)

theorem rare_count (hb : 0 < β) (K : ℝ) :
    ∀ᶠ A in atTop, ∀ {i : ℕ}, (i:ℝ) ≤ K*A →
      i*((2*A^4+1)^4*Real.exp (-β*A)) ≤ (allowance β A ^ (-300:ℤ))^2 := by
  filter_upwards [allowance_length hb,(allowance_top hb).eventually (eventually_ge_atTop K)]
    with A ha hk
  intro i hi
  have hx := ha.big
  have h₀ := ha.pos
  have he : Scale (allowance β A) 2 (i:ℝ) :=
    ⟨hx,Nat.cast_nonneg _,hi.trans ((mul_le_mul hk ha.le ha.nn h₀.le).trans_eq (by
      rw [zpow_one,show (2:ℤ) = ((2:ℕ):ℤ) by rfl,zpow_natCast,sq]))⟩
  have hh : Scale (allowance β A) 6 (2*A^4+1) := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    exact ((Scale.fixed hx (by norm_num : (0:ℝ) ≤ 2) hx).mul ha.sq.sq).add (Scale.one hx)
      (by decide) (by decide)
  have ht : Scale (allowance β A) (-1000) (Real.exp (-β*A)) := by
    refine ⟨hx,(Real.exp_pos _).le,?_⟩
    rw [allowance,show (-1000:ℤ) = -(((1000:ℕ):ℤ)) by rfl,zpow_neg,zpow_natCast,
      ← Real.exp_nat_mul,← Real.exp_neg,Real.exp_le_exp]
    norm_num
    linarith
  rw [show (2*A^4+1)^4=((2*A^4+1)^2)^2 by ring,
    show (allowance β A ^ (-300:ℤ))^2 = allowance β A ^ (-600:ℤ) by
      rw [sq,← zpow_add₀ h₀.ne']; rfl]
  exact ((he.mul (hh.sq.sq.mul ht)).widen (by decide)).le

theorem distant_rare (hb : 0 < β) (hu : β ≤ 1) (hk : 0 < κ) :
    ∀ᶠ A in atTop, ∀ {σ : ℝ}, Real.exp (-2*A) ≤ σ →
      Scale (allowance β A) (-300) (Real.exp (-(κ*A^2))) ∧
      Scale (allowance β A) 0 (Real.exp (-32*A)*(σ^12)⁻¹) ∧
      Scale (allowance β A) 0 (Real.exp (-(κ*A^2))*(σ^12)⁻¹) := by
  filter_upwards [allowance_length hb,eventually_ge_atTop (32/κ)] with A ha hl
  intro σ hs
  have hp := ha.nn
  have hm : Real.exp (-(κ*A^2)) ≤ Real.exp (-32*A) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hk).mp hl) hp]
  have hσ := (Real.exp_pos _).trans_le hs
  have hh : Scale (allowance β A) 0 (Real.exp (-32*A)*(σ^12)⁻¹) := by
    refine ⟨ha.big,by positivity,?_⟩
    rw [zpow_zero,← div_eq_mul_inv,div_le_one (by positivity)]
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hs 12)
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    norm_num
    linarith only [hp]
  refine ⟨⟨ha.big,(Real.exp_pos _).le,hm.trans ?_⟩,hh,
    hh.shrink (by positivity) (mul_le_mul_of_nonneg_right hm (by positivity))⟩
  rw [allowance,show (-300:ℤ) = -(((300:ℕ):ℤ)) by rfl,zpow_neg,zpow_natCast,
      ← Real.exp_nat_mul,← Real.exp_neg,Real.exp_le_exp]
  norm_num
  linarith only [hp,mul_le_mul_of_nonneg_right hu hp]

end Critical.Shield.Method.Vary.Gauge.Shot

