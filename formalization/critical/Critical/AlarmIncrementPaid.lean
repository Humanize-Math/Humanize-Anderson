import Critical.AlarmIncrementRows
import Critical.AlarmTestingExclusion
import FixedMass.NonlinearRelativeRemainderLimit

/-! Any logarithmic series of the preceding localized cell estimates
is negligible at the fixed selection price, up to the geometric
endpoint error. A clipping cost of three is sufficient. -/
noncomputable section
namespace Critical.Shield.Alarm.Increment
open Seed FixedMass MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {X : Z → ℝ} {K L r J : ℝ} {p : ℕ}

theorem drift_zero (K : ℝ) (p : ℕ) :
    Tendsto (fun L => drift K L p) atTop (𝓝 0) := by
  have hh := (tendsto_coarse_logPower_mul_rpow (p+5)
    (show (1:ℝ)/4 ≤ 1/2 by norm_num)).const_mul (budget K*K^2)
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [Real.rpow_neg hx,drift,small,Real.sqrt_eq_rpow]
  simp only [one_div]
  ring

theorem palette (K : ℝ) : ∀ᶠ L : ℝ in atTop, K*(K*(1+Real.log L)^4) ≤ Real.exp L := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_poly_mul_exp_neg_le_exp (C := K^2)
    (p := 4) (show (0:ℝ) < 1 by norm_num)] with L hL hp
  rw [zero_mul,neg_zero,Real.exp_zero,one_mul,Real.exp_neg,
    ← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul,
    show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hp
  rw [← mul_assoc,← sq]
  have hl := Real.log_nonneg hL
  have hh := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hL)
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) (show 1+Real.log L ≤ L by linarith) 4) (sq_nonneg K)) hp

private theorem price {c : ℝ} (hc : c < 3) (hk : 0 < K) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (-(3*L))+K*(1+Real.log L)*(4*Real.exp (-(4*L))) ≤ Real.exp (-c*L) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_poly_mul_exp_neg_le_exp (C := 1+4*K) (p := 1) hc] with L hl hh
  rw [Real.rpow_one] at hh
  have hL := zero_lt_one.trans_le hl
  have hM : Real.exp (-(4*L)) ≤ Real.exp (-(3*L)) :=
    Real.exp_le_exp.mpr (by linarith only [hL])
  have hd : 1+Real.log L ≤ L := by linarith only [Real.log_le_sub_one_of_pos hL]
  have he := mul_le_mul_of_nonneg_left hd hk.le
  have hx := Real.log_nonneg hl
  rw [neg_mul]
  refine le_trans ?_ hh
  have h₀ := mul_le_mul he (mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ) ≤ 4))
    (by positivity) (by positivity)
  have h₁ := le_mul_of_one_le_left (Real.exp_pos (-(3*L))).le hl
  linarith only [h₀,h₁]

variable {β M : ℝ} {s : Setup β} {m : Method s} {scope : Course Z m → Prop}
    {v : ℕ → Visit μ scope}

def Applied (v : ℕ → Visit μ scope) (X : ℕ → Z → ℝ) (η : ℕ → ℝ)
    (K H A : ℝ) (p : ℕ) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    ∃ bad : Set Z, μ.real bad ≤ Real.exp (-(3*length v n)) ∧
      Nonempty (Row μ (X n) (length v n) (η n) K H (A+e n) p bad)

theorem Applied.paid {Y : ℕ → Z → ℝ} {η : ℕ → ℝ} {H A : ℝ}
    (b : Applied v Y η K H A p) (hk : 0 < K) (hH : 0 ≤ H)
    (hl : Tendsto (length v) atTop atTop) (hr : rate M < 3) :
    Paid v M Y (fun n => H*(cost K*η n^2*count (η n))+A) := by
  obtain ⟨e,he,hb⟩ := b
  obtain ⟨c,hc,hc'⟩ := exists_between hr
  have h₀ := (((drift_zero K p).comp hl).const_mul H).add he
  rw [mul_zero,add_zero] at h₀
  refine ⟨_,h₀,c,hc,?_⟩
  filter_upwards [hb,hl.eventually_ge_atTop 1,hl.eventually (palette K),
    hl.eventually (price hc' hk)] with n hn hL hK hp
  obtain ⟨bad,hs,⟨a⟩⟩ := hn
  rw [← ofReal_measureReal (μ := μ) (measure_ne_top μ _)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (((a.tail hk hH hL hK).trans (add_le_add hs le_rfl)).trans hp)
  refine measureReal_mono ?_
  intro z hz
  change _ + (H*drift K (length v n) p + e n) < ‖Y n z‖ at hz
  rw [Real.norm_eq_abs] at hz
  exact lt_of_eq_of_lt (by ring) hz

end Critical.Shield.Alarm.Increment

