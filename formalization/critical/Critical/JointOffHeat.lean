import Critical.JointOffPolar

/-! The two real heat readings of a retained inverse satisfy the
pointwise locality and off-diagonal bounds required of source
kernels, uniformly in the length of the tape. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {t w δ R κ C γ D H c : ℝ} {ht : 0 < t}
  {x y z : UnitTorus} {j : ℕ}

def speed (c κ γ : ℝ) := min c (min κ γ/(64*256))

def constant (D H c κ γ δ C : ℝ) : ℝ :=
  2*entryCost δ C κ * Real.exp (speed c κ γ*D) + 8*C^2/δ^2*H

theorem speed_pos (hc : 0 < c) (hk : 0 < κ) (hg : 0 < γ) :
    0 < speed c κ γ := by unfold speed; positivity

theorem constant_nonneg (hH : 0 ≤ H) (hd : 0 < δ) (D c κ γ C : ℝ) :
    0 ≤ constant D H c κ γ δ C := by unfold constant entryCost; positivity

theorem constant_ge (hD : 0 ≤ D) (hc : 0 < c)
    (hk : 0 < κ) (hg : 0 < γ) (hd : 0 < δ) (C : ℝ) :
    2*entryCost δ C κ + 8*C^2/δ^2*H ≤ constant D H c κ γ δ C :=
  add_le_add (le_mul_of_one_le_right (by unfold entryCost; positivity)
    (Real.one_le_exp_iff.mpr (mul_nonneg (speed_pos hc hk hg).le hD))) le_rfl

theorem off_diagonal (b : Sources a d w ht C γ)
    (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ) (hk : 0 < κ)
    (p : Medium a d (w^2) δ) (hp : p.Localize κ) (x y : UnitTorus) :
    w^6*|heat ht p (x,y)| ≤
      entryCost δ C κ * Real.exp (-(min κ γ/64*(dist x y/w))) := by
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (pow_nonneg hw.le 6)).trans ?_
  rcases dist_nonneg (x := x) (y := y) |>.eq_or_lt with h|h
  · rw [← h,zero_div,mul_zero,neg_zero,Real.exp_zero,mul_one]
    exact (b.range hw hd p).trans (le_max_left _ _)
  have he := b.outside hw hu hd hk p hp (div_pos h hw)
    (show dist x y/w*w ≤ dist x y by rw [div_mul_cancel₀ _ hw.ne'])
  exact he.trans ((mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le).trans_eq
      (by unfold entryCost; congr 2; ring))

private theorem ball_cover (hr : 0 < R) (hw : 0 < w) (hx : dist x z ≤ R/(32*Real.pi)) :
    testing (48*(R/w/256*w)) x ⊆ testing (R/4) z := by
  have hp : R/(32*Real.pi) ≤ R/16 :=
    div_le_div_of_nonneg_left hr.le (by norm_num) (by linarith only [Real.two_le_pi])
  intro u hu
  change dist u x ≤ 48*(R/w/256*w) at hu
  rw [show R/w/256*w = R/256 by field_simp; ring] at hu
  change dist u z ≤ R/4
  linarith only [dist_triangle u x z,hx,hp,hu]

private theorem unscale (hw : 0 < w) {X E A : ℝ} (h : w^6*X ≤ A*E) :
    X ≤ A*w⁻¹^6*E := by
  rw [inv_pow,mul_right_comm,← div_eq_mul_inv,le_div_iff₀ (pow_pos hw 6),mul_comm]
  exact h

theorem local_heat (b : Sources a d w ht C γ) (hw : 0 < w) (hu : w ≤ 1)
    (hd : 0 < δ) (hk : 0 < κ) (hD : 0 ≤ D) (hH : 0 ≤ H) (hc : 0 < c)
    (p : Tape j → Medium a d (w^2) δ) (hp : ∀ u, (p u).Localize κ)
    (hf : ∀ {R : ℝ}, D*w ≤ R → ∀ {u v : Tape j} {z : UnitTorus}, matchOn j u v z R →
      FormError (ham (p u)) (ham (p v)) (w^2) (H*Real.exp (-(c*(R/w)))) (testing (R/4) z)) :
    Source.Local (fun u => heat ht (p u)) w (constant D H c κ γ δ C) (speed c κ γ) := by
  let V := entryCost δ C κ
  let S := speed c κ γ
  have hv : 0 ≤ V := by unfold V entryCost; positivity
  have hs : 0 < S := speed_pos hc hk b.rate
  have hs₁ : S ≤ min κ γ/(64*256) := min_le_right _ _
  have hs₂ : S ≤ c := min_le_left _ _
  have he := constant_ge (H := H) hD hc hk b.rate hd C
  have he' : V ≤ constant D H c κ γ δ C :=
    le_trans (by linarith only [hv,show 0 ≤ 8*C^2/δ^2*H by positivity] :
      V ≤ 2*V + 8*C^2/δ^2*H) he
  constructor
  · intro u x y
    apply unscale hw
    refine (off_diagonal b hw hu hd hk _ (hp u) x y).trans
      (mul_le_mul he' (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (hv.trans he'))
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [hs₁,hs])
      (div_nonneg dist_nonneg hw.le))
  intro R hr z u v hmatch x y hx _
  apply unscale hw
  have hr' : 0 < R := by simpa only [zero_mul] using ((lt_div_iff₀ (by positivity : 0 < 32*Real.pi)).mp (hw.trans_le hr))
  have hq := div_pos hr' hw
  by_cases h : D*w ≤ R
  · have hh := hf h hmatch
    have hh' : FormError (ham (p u)) (ham (p v)) (w^2) (H*Real.exp (-(c*(R/w))))
        (testing (48*(R/w/256*w)) x) :=
      fun f hu => hh f (hu.mono fun _ hz h₀ => hz (fun h₁ => h₀ (ball_cover hr' hw hx h₁)))
    have hd' := difference (y := y) b hw hu hd hk _ _ (hp u) (hp v)
      (by positivity : 0 < R/w/256) (by positivity) hh'
    have h₁ : Real.exp (-(min κ γ*(R/w/256/64))) ≤ Real.exp (-(S*(R/w))) :=
      Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hs₁ hq.le])
    have h₂ : Real.exp (-(c*(R/w))) ≤ Real.exp (-(S*(R/w))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hs₂ hq.le))
    refine hd'.trans (le_trans ?_ (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le))
    rw [add_mul,← mul_assoc (8*C^2/δ^2)]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by unfold entryCost; positivity))
      (mul_le_mul_of_nonneg_left h₂ (by positivity))
  · have h₀ (l : Tape j) : w^6*|heat ht (p l) (x,y)| ≤ V :=
      (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (pow_nonneg hw.le 6)).trans
        ((b.range hw hd (p l)).trans (le_max_left _ _))
    have h₁ : 1 ≤ Real.exp (S*D) * Real.exp (-(S*(R/w))) := by
      rw [← Real.exp_add,Real.one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left ((div_lt_iff₀ hw).mpr (not_le.mp h)).le hs.le]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (pow_nonneg hw.le 6)).trans ?_
    rw [mul_add]
    refine (add_le_add (h₀ u) (h₀ v)).trans ?_
    unfold constant
    rw [add_mul,mul_assoc (2*entryCost δ C κ)]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact (show V+V = 2*V by ring).trans_le (le_mul_of_one_le_right (by positivity) h₁)

end Critical.Shield.Alarm.OffBall.Collar



