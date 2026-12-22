import Critical.SpatialNest
import Critical.SpatialRare

/-! A microscopic net and all subsets of a dyadic history can
be paid for with a fixed number of conditioning steps. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 105000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}


variable {T c : ℝ} {i k h : ℕ}

def possible (τ T M : ℝ) :=
  (Finset.range ⌈12*M⌉₊).filter (fun i => τ ≤ quarterTime T i)

theorem mem_possible (ht : T ≤ 0) (hτ : Real.exp (-6*M) ≤ τ)
    (hi : τ ≤ quarterTime T i) : i ∈ possible τ T M := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,hi⟩
  have he := hτ.trans hi
  rw [quarterTime,le_div_iff₀ (by positivity)] at he
  have h₀ : Real.exp (-6*M+((i+1:ℕ):ℝ)*Real.log 4) ≤ Real.exp (2*T) := by
    rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 4)]
    exact he
  have h₁ : 1/2 ≤ Real.log 4 := le_trans (by norm_num)
    (Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 4))
  have hl := Real.exp_le_exp.mp h₀
  push_cast at hl
  have h₂ : (i:ℝ) < 12*M := by
    linarith only [ht,hl,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (i:ℝ)+1 by positivity)]
  exact_mod_cast h₂.trans_le (Nat.le_ceil _)

theorem radius_min (hτ : Real.exp (-6*M) ≤ τ)
    (hi : τ ≤ quarterTime T i) : Real.exp (-3*M) ≤ stepRadius T i := by
  apply Real.le_sqrt_of_sq_le
  rw [sq,← Real.exp_add,show -3*M+ -3*M = -6*M by ring]
  exact (hτ.trans hi).trans (le_mul_of_one_le_left (quarter_pos _ _).le (by norm_num))

theorem possible_cost (hm : 1 ≤ M) :
    (2:ℝ)^(possible τ T M).card ≤ Real.exp (13*M) := by
  have hc : (possible τ T M).card ≤ ⌈12*M⌉₊ :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  refine (pow_le_pow_left₀ (by norm_num) he _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have hl := Nat.ceil_lt_add_one (by linarith only [hm] : 0 ≤ 12*M)
  linarith only [hm,hl,(Nat.cast_le (α := ℝ)).mpr hc]

def separationCount (c : ℝ) := ⌈48/c⌉₊

theorem Nested.estimate [IsProbabilityMeasure μ] {E : ℕ → Set Z}
    (hm : 1 ≤ M) (hc : 0 < c) (hk : (separationCount c:ℝ) ≤ M)
    (hE : Nested μ E (possible τ T M) h (Real.exp (-c*M)) (Real.exp (-48*M))) :
    μ.real (many E (possible τ T M) h (separationCount c)) ≤ Real.exp (-34*M) := by
  have h₀ : 0 ≤ M := by linarith
  have h₁ : 48 ≤ separationCount c*c := (div_le_iff₀ hc).mp (Nat.le_ceil _)
  have h₂ : Real.exp (-c*M) ^ separationCount c ≤ Real.exp (-48*M) := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right h₁ h₀]
  refine (hE.price (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) h₀))
    (Real.exp_pos _).le _).trans ?_
  have h₃ : (1:ℝ)+separationCount c ≤ Real.exp M := by linarith only [hk,Real.add_one_le_exp M]
  refine (mul_le_mul (possible_cost hm) (add_le_add h₂ le_rfl) (by positivity)
    (Real.exp_pos _).le).trans ?_
  rw [← one_add_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₃
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

end Critical.Shield.Spatial
