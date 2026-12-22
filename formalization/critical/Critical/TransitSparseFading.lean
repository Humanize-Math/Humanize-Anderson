import Critical.ResetRates

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Filter Reset
open scoped FixedMass
local instance transitSFading : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Z : Type*} {β M C : ℝ}

def taper (β c : ℝ) := c*β/3000

def pulseBill (β M : ℝ) (E : Set Z) (z : Z) :=
  Real.exp (β*M/500) + E.indicator (fun _ => Real.exp (M/20)) z

theorem pulseBill_nn (β M : ℝ) (E : Set Z) (z : Z) : 0 ≤ pulseBill β M E z :=
  add_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) z)

theorem pulseBill_measurable [MeasurableSpace Z] (β M : ℝ) {E : Set Z} (hE : MeasurableSet E) :
    Measurable (pulseBill β M E) :=
  measurable_const.add (measurable_const.indicator hE)

variable {c e D : ℝ}

/-- Choosing a smaller exponential slope preserves locality when the
unweighted bound loses only an arbitrarily small exponential. -/
theorem pulse_damping (hβ : 0 < β) (hb : β ≤ 1) (hc : 0 < c) (hM : 0 ≤ M)
    {d : ℝ} (hd : 0 ≤ d) {E : Set Z} {z : Z}
    (h₁ : z ∉ E → e ≤ Real.exp (β*M/700))
    (h₂ : e ≤ Real.exp (M/25-c*d)) :
    e ≤ Real.exp (-taper β c*d)*pulseBill β M E z := by
  have hc' : 0 ≤ c*d := mul_nonneg hc.le hd
  have ht := mul_le_mul_of_nonneg_right hb hc'
  have hu : Real.exp (β*M/500) ≤ pulseBill β M E z :=
    le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) z)
  by_cases hz : z ∈ E
  · have he : Real.exp (M/20) ≤ pulseBill β M E z := by
      rw [pulseBill,Set.indicator_of_mem hz]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
    refine h₂.trans (le_trans ?_ (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le))
    rw [← Real.exp_add,Real.exp_le_exp,taper]
    linarith only [hM,hc',ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le)
  rw [← Real.exp_add,taper]
  rcases le_total (c*d) M with h|h
  · refine (h₁ hz).trans (Real.exp_le_exp.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left h hβ.le,mul_nonneg hβ.le hM]
  · refine h₂.trans (Real.exp_le_exp.mpr ?_)
    linarith only [hM,h,ht,mul_nonneg hβ.le hM]

def PulseCosts (β c C D M : ℝ) :=
  ∀ {w τ n : ℝ}, 0 < w → w ≤ 1 → Real.exp (-M/30) ≤ τ → 0 < n → n ≤ M →
    C*n^2*Real.exp (β*M/900) ≤ Real.exp (β*M/700) ∧
    ∀ x y b : UnitTorus, dist y b ≤ w →
      D*n^2*(w^2/τ)*Real.exp (-c*(dist x y/w)) ≤ Real.exp (M/25-c*(dist b x/w))

theorem pulse_costs (hβ : 0 < β) (hc : 0 < c) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∀ᶠ M : ℝ in atTop, PulseCosts β c C D M := by
  filter_upwards [eventually_poly (by positivity : 0 < β/4000) 2 C,
    eventually_poly (by norm_num : (0:ℝ) < 1/200) 2 (D*Real.exp c)]
    with M h₁ h₂ w τ n hw hu hτ hn hm
  have hp := hn.trans_le hm
  have ht := (Real.exp_pos _).trans_le hτ
  have hs := pow_le_pow_left₀ hn.le hm 2
  constructor
  · refine (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hs hC).trans h₁) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_nonneg hβ.le hp.le]
  intro x y b hy
  have hh : dist b x/w ≤ 1+dist x y/w := by
    rw [div_le_iff₀ hw,add_mul,one_mul,div_mul_cancel₀ _ hw.ne',dist_comm b x,add_comm]
    exact (dist_triangle x y b).trans (add_le_add_left hy _)
  have he : Real.exp (-c*(dist x y/w)) ≤ Real.exp c * Real.exp (-c*(dist b x/w)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hh hc.le]
  have hv : w^2/τ ≤ Real.exp (M/30) := by
    rw [neg_div,Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)] at hτ
    rw [div_le_iff₀ ht,mul_comm]
    exact (pow_le_one₀ hw.le hu).trans hτ
  calc
    _ ≤ D*M^2*Real.exp (M/30)*(Real.exp c * Real.exp (-c*(dist b x/w))) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hs hD) hv (by positivity) (by positivity))
        he (by positivity) (by positivity)
    _ = D*Real.exp c*M^2*(Real.exp (M/30)*Real.exp (-c*(dist b x/w))) := by ring
    _ ≤ Real.exp (1/200*M)*(Real.exp (M/30)*Real.exp (-c*(dist b x/w))) :=
      mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      linarith only [hp]

end Critical.Shield.Spatial
