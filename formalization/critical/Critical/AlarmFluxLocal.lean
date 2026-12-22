import Critical.AlarmFluxNear

/-! Locality of the marked two-point heat reading. The exponent is
uniform over all tape lengths and all retained insertion times. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Decay Collar

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {t w δ R κ C γ D H c : ℝ} {ht : 0 < t}
  {x y z : UnitTorus} {j : ℕ}


def budget (D H c κ γ δ C : ℝ) :=
  max (farCost δ C κ)
    (max (2*(C/δ)^2*Real.exp (rate κ γ c*D)) (6*slopeCost δ C κ H*(C/δ)))

theorem budget_nn (hd : 0 < δ) (hC : 0 < C) (D H c κ γ : ℝ) :
    0 ≤ budget D H c κ γ δ C := by
  exact le_trans (show 0 ≤ farCost δ C κ by unfold farCost tip; positivity) (le_max_left _ _)

private theorem pair_diff {u v u' v' : UnitTorusL2} {A B : ℝ}
    (hu : ‖u‖ ≤ A) (hv' : ‖v'‖ ≤ A) (h : ‖u-u'‖ ≤ B) (h' : ‖v-v'‖ ≤ B) :
    |(⟪u,v⟫_ℂ).re - (⟪u',v'⟫_ℂ).re| ≤ 2*B*A := by
  rw [← Complex.sub_re,show ⟪u,v⟫_ℂ - ⟪u',v'⟫_ℂ = ⟪u,v-v'⟫_ℂ + ⟪u-u',v'⟫_ℂ by
    rw [inner_sub_left,inner_sub_right]; abel]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  refine (add_le_add ((norm_inner_le_norm _ _).trans
    (mul_le_mul hu h' (norm_nonneg _) ((norm_nonneg _).trans hu)))
    ((norm_inner_le_norm _ _).trans
      (mul_le_mul h hv' (norm_nonneg _) ((norm_nonneg _).trans h)))).trans_eq ?_
  ring

theorem local_slot (b : Sources a d w ht C γ) (hw : 0 < w) (hu : w ≤ 1)
    (hd : 0 < δ) (hk : 0 < κ) (hH : 0 ≤ H) (hc : 0 < c)
    (p : Tape j → Medium a d (w^2) δ) (hp : ∀ u, (p u).Localize κ)
    (hf : ∀ {R : ℝ}, D*w ≤ R → ∀ {u v : Tape j} {z : UnitTorus}, matchOn j u v z R →
      FormError (ham (p u)) (ham (p v)) (w^2) (H*Real.exp (-(c*(R/w)))) (testing (R/4) z)) :
    Source.Local (fun u => slot ht (p u)) w (budget D H c κ γ δ C) (rate κ γ c) := by
  let V := budget D H c κ γ δ C
  let S := rate κ γ c
  have hs : 0 < S := rate_pos hk b.rate hc
  have hv : 0 ≤ V := budget_nn hd b.size _ _ _ _ _
  have hs₁ : S ≤ min κ γ/128 :=
    (min_le_left _ _).trans (div_le_div_of_nonneg_left (le_min hk.le b.rate.le)
      (by norm_num) (by norm_num))
  constructor
  · intro u x y
    refine (far b hw hu hd hk _ (hp u) x y).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hs₁
        (div_nonneg dist_nonneg hw.le)))) (Real.exp_pos _).le
      (mul_nonneg hv (by positivity))
  intro R hr z u v hmatch x y hx hy
  have hr' : 0 < R := by
    simpa only [zero_mul] using ((lt_div_iff₀ (by positivity : 0 < 32*Real.pi)).mp (hw.trans_le hr))
  by_cases h : D*w ≤ R
  · have hh := hf h hmatch
    have h₁ := vector_change b hw hu hd hk _ _ (hp u) (hp v) hH hr' hx hh
    have h₂ := vector_change b hw hu hd hk _ _ (hp u) (hp v) hH hr' hy hh
    rw [slot_eq,slot_eq,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (w^2)⁻¹)]
    refine (mul_le_mul_of_nonneg_left
      (pair_diff (vector_norm b hw hd (p u) x) (vector_norm b hw hd (p v) y) h₁ h₂)
      (by positivity)).trans ?_
    have he : 6*slopeCost δ C κ H*(C/δ) ≤ V := (le_max_right _ _).trans (le_max_right _ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
      (by positivity : 0 ≤ w⁻¹^6)) (Real.exp_pos _).le)
    rw [← inv_pow]
    exact le_of_eq (by ring)
  · have h₀ : 1 ≤ Real.exp (S*D)*Real.exp (-(S*(R/w))) := by
      rw [← Real.exp_add,Real.one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left ((div_lt_iff₀ hw).mpr (not_le.mp h)).le hs.le]
    have he : 2*(C/δ)^2*Real.exp (S*D) ≤ V := (le_max_left _ _).trans (le_max_right _ _)
    refine (abs_sub _ _).trans ((add_le_add (slot_abs b hw hd (p u) x y)
      (slot_abs b hw hd (p v) x y)).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ w⁻¹^6)) (Real.exp_pos _).le)
    change _ ≤ _ * Real.exp (-(S*(R/w)))
    linarith only [mul_le_mul_of_nonneg_left h₀ (show 0 ≤ (C/δ)^2*w⁻¹^6 by positivity)]

end Critical.Shield.Alarm.OffBall.Source.Mark

