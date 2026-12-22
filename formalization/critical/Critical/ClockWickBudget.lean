import Critical.ClockWickEdge

/-! Rates and Fourier residuals share the same scale along the path. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}


open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference

variable {N δ : ℝ}




namespace WickPrefix

theorem row_speeds {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ {b f L p c : ℝ}, b ≤ C/N → f ≤ tiny N^249 → |L| ≤ tiny N^750 →
      (1/2)/N ≤ p → N = c^16 → 0 < c →
      2*(b+f) ≤ tiny N^237 ∧ |L/p| ≤ tiny N^237 ∧
        b ≤ tiny N^249 ∧ 1/c^12 ≤ tiny N^249 ∧ 600*tiny N^249 ≤ tiny N^237 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),tiny_margins C,tiny_margins 600]
    with N hn h₁ h₂
  intro b f L p c hb hf hl hp he hc
  have hz := zero_lt_one.trans_le hn
  have hu := tiny_pos hz
  have hs (i j : ℕ) (hij : i ≤ j) := pow_le_pow_of_le_one hu.le (tiny_small hn) hij
  have hw : b ≤ tiny N^249 := by
    have hh := mul_le_mul_of_nonneg_right h₁ (pow_nonneg hu.le 249)
    rw [div_eq_mul_inv,← tiny_512 hz] at hb
    linarith only [hb,hh,mul_le_mul_of_nonneg_left (hs 250 512 (by decide)) hC,pow_nonneg hu.le 249]
  have hv : 600*tiny N^249 ≤ tiny N^237 := by
    linarith only [mul_le_mul_of_nonneg_right h₂ (pow_nonneg hu.le 237),hs 238 249 (by decide),
      pow_nonneg hu.le 237]
  refine ⟨by linarith only [hw,hf,hv,pow_nonneg hu.le 249],?_,hw,?_,hv⟩
  · have hp' : 0 < p := lt_of_lt_of_le (by positivity) hp
    rw [abs_div,abs_of_pos hp',div_le_iff₀ hp']
    rw [div_eq_mul_inv,← tiny_512 hz] at hp
    linarith only [hl,mul_le_mul_of_nonneg_left hp (pow_nonneg hu.le 237),
      mul_le_mul_of_nonneg_right h₂ (pow_nonneg hu.le 749),pow_nonneg hu.le 749]
  · have hh : tiny N^384 = 1/c^12 := by
      rw [he,tiny,← Real.rpow_natCast_mul hc.le,← Real.rpow_mul_natCast hc.le,
        one_div,← Real.rpow_natCast,← Real.rpow_neg hc.le]
      norm_num
    rw [← hh]
    exact hs _ _ (by decide)

theorem product_budget {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ {A p o t : ℝ}, (1/2)/N ≤ p →
      A ≤ C/N*(tiny N^505 + Real.exp (-(t-o))) →
      7*tiny N^237*TwoLoop.Physical.Character.allowance*(A/p) ≤ threshold N o t := by
  let a := TwoLoop.Physical.Character.allowance
  have ha : 0 ≤ a := by unfold a;linarith only [allowance_lo]
  filter_upwards [eventually_ge_atTop (1:ℝ),tiny_margins (1000000000000000000*(14*a*C))]
    with N hn h
  intro A p o t hp hA
  have hz := zero_lt_one.trans_le hn
  have hu := tiny_pos hz
  have hp' : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hh : A/p ≤ 2*C*(tiny N^505+Real.exp (-(t-o))) := by
    rw [div_le_iff₀ hp']
    refine hA.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity)))
    exact le_of_eq (by ring)
  refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ 7*tiny N^237*a by positivity)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hu.le (tiny_small hn) (by decide : 737 ≤ 742)) (show 0 ≤ a*C by positivity)
  have h₂ := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hu.le (tiny_small hn) (by decide : 1 ≤ 237)) (show 0 ≤ a*C*Real.exp (-(t-o)) by positivity)
  change 7*tiny N^237*a*(2*C*(tiny N^505+Real.exp (-(t-o)))) ≤ _
  unfold threshold
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h (pow_nonneg hu.le 736),
    mul_le_mul_of_nonneg_right h (Real.exp_pos (-(t-o))).le,pow_nonneg hu.le 736,Real.exp_pos (-(t-o))]

theorem threshold_mono {M : ℝ} (hn : 0 < N) (hm : N ≤ M) (o t : ℝ) :
    threshold M o t ≤ threshold N o t :=
  div_le_div_of_nonneg_right (add_le_add (pow_le_pow_left₀ (tiny_pos (hn.trans_le hm)).le
    (Real.rpow_le_rpow_of_nonpos hn hm (by norm_num)) _) le_rfl) (by norm_num)

end WickPrefix
end Critical.Shield.Method
