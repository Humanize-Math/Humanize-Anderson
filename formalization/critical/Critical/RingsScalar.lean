import Critical.RingsFlow

/-! Scale factors for the hole-filling induction. The inner-sum bound
decays like n to the power −3/2, summable over O(n) inserted layers. -/
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance ringsScalarInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
local notation "ν₀" => (volume : Measure UnitTorus)
variable {r s t w k D C B n M : ℝ} {a : RealAxis.HeatSymbol} {z : UnitTorus}
    {G : KineticMatrix} {A : Hamiltonian} {V : UnitTorusOperator}

variable {R K α d L : ℝ}

def loss (B M n : ℝ) := 32768*((fee B M + 2*M)/(n*Real.sqrt n))
def far (M : ℝ) := 2*M*32768^2

theorem loss_nn (hM : 0 ≤ M) (hn : 0 ≤ n) : 0 ≤ loss B M n := by
  have := fee_nn B hM
  unfold loss
  positivity

theorem choose_exponent (B : ℝ) (hd : 0 < d) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1/2 ∧ 24*B^2*((128:ℝ)^α-1) ≤ d/4 := by
  have h : Continuous (fun x : ℝ => 24*B^2*((128:ℝ)^x-1)) := by fun_prop (disch := norm_num)
  have he : 24*B^2*((128:ℝ)^(0:ℝ)-1) < d/4 := by
    rw [Real.rpow_zero,sub_self,mul_zero]
    positivity
  have hh : ∀ᶠ x in 𝓝[>] (0:ℝ), x ≤ 1/2 ∧ 24*B^2*((128:ℝ)^x-1) ≤ d/4 :=
    ((eventually_le_nhds (by norm_num : (0:ℝ) < 1/2)).and
      ((h.continuousAt.eventually (gt_mem_nhds he)).mono (fun _ hx => le_of_lt hx))).filter_mono
        nhdsWithin_le_nhds
  have hi : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  exact (hi.and hh).exists

private theorem fixed_ratio {q : ℝ} (hM : 0 ≤ M) (hn : 1 ≤ n) (hq : 1 ≤ q)
    (ha : α ≤ 1/2) (hl : n < q → q = Real.sqrt t/s) :
    min (fee B M/n^2) (2*M*s^2/t)*q^α ≤ (fee B M + 2*M)/(n*Real.sqrt n) := by
  have hp := zero_lt_one.trans_le hn
  have hp' := zero_lt_one.trans_le hq
  have hf := fee_nn B hM
  have h₀ : q^α ≤ Real.sqrt q := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hq ha
  rcases le_or_gt q n with h|h
  · have hs := Real.sqrt_le_sqrt h
    calc
      _ ≤ fee B M/n^2*Real.sqrt n := mul_le_mul (min_le_left _ _)
        (h₀.trans hs) (by positivity) (by positivity)
      _ = fee B M/(n*Real.sqrt n) := by
        field_simp
        linear_combination fee B M * n * (Real.sq_sqrt hp.le)
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  have he : 2*M*s^2/t = 2*M/q^2 := by
    rw [hl h,div_pow]
    by_cases ht : 0 < t
    · rw [Real.sq_sqrt ht.le,div_div_eq_mul_div]

    exfalso
    rw [hl h,Real.sqrt_eq_zero_of_nonpos (le_of_not_gt ht),zero_div] at hp'
    exact lt_irrefl _ hp'
  calc
    _ ≤ 2*M/q^2*Real.sqrt q := mul_le_mul (min_le_right _ _ |>.trans_eq he)
      h₀ (by positivity) (by positivity)
    _ = 2*M/(q*Real.sqrt q) := by
      field_simp
      linear_combination 2*M*q*(Real.sq_sqrt hp'.le)
    _ ≤ _ := (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*M) (by positivity : 0 < n*Real.sqrt n)
      (mul_le_mul h.le (Real.sqrt_le_sqrt h.le) (Real.sqrt_nonneg _) hp'.le)).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hf) (by positivity))

theorem weighted (hs : 0 < s) (hR : 0 < R) (hM : 0 ≤ M) (hn : 1 ≤ n)
    (ht : 0 < t) (ha : α ≤ 1/2) :
    min (fee B M/n^2) (2*M*s^2/t) * (32768*max s (Real.sqrt t)/R)^α ≤
      loss B M n*(s/R)^α := by
  let q := max s (Real.sqrt t)/s
  have hq : 1 ≤ q := (one_le_div hs).mpr (le_max_left _ _)
  have he : n < q → q = Real.sqrt t/s := by
    intro hh
    rcases le_total s (Real.sqrt t) with h|h
    · exact congrArg (· / s) (max_eq_right h)
    unfold q at hh
    rw [max_eq_left h,div_self hs.ne'] at hh
    exact False.elim (not_lt.mpr hn hh)
  have hp : 0 ≤ q := zero_le_one.trans hq
  rw [show 32768*max s (Real.sqrt t)/R = 32768*q*(s/R) by unfold q; field_simp,
    Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) hp,
    ← mul_assoc,loss]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_left_comm]
  exact mul_le_mul (by simpa only [Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (32768:ℝ))
      (show α ≤ 1 by linarith only [ha]))) (fixed_ratio hM hn hq ha he)
    (mul_nonneg (le_min (div_nonneg (fee_nn _ hM) (sq_nonneg _)) (by positivity)) (by positivity))
    (by norm_num)

theorem remote (hs : 0 < s) (hR : 0 < R) (hM : 0 ≤ M) (ht : 0 < t)
    (hh : 32768*s ≤ R) (hf : R < 32768*max s (Real.sqrt t)) :
    2*M*s^2/t ≤ far M*(s/R)^2 := by
  have hc : s < Real.sqrt t := lt_of_not_ge fun h => by
    rw [max_eq_left h] at hf
    exact not_lt.mpr hh hf
  rw [max_eq_right hc.le] at hf
  have hi := pow_le_pow_left₀ hR.le hf.le 2
  rw [mul_pow,Real.sq_sqrt ht.le] at hi
  rw [far,div_pow,← mul_div_assoc,div_le_div_iff₀ ht (by positivity)]
  exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2*M*s^2)).trans_eq (by ring)

end Critical.Shield.Rings
