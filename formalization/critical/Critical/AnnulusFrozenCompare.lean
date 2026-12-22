import Critical.AnnulusFrozenCost
import Critical.AnnulusFrozenChoice
import Critical.MaskOptimizer

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenCompareInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

theorem difference (a b : HeatSymbol) (F : Screen.Form)
    (hc : ‖Screen.corr b t - Screen.corr a t‖ ≤ D) (u : UnitTorusDomain) :
    Screen.level b F t u - Screen.level a F t u ≤ D * Screen.mass u := by
  let T := Screen.corr b t - Screen.corr a t
  let v : UnitTorusL2 := u
  have hh : (⟪T v,v⟫_ℂ).re ≤ D*‖v‖^2 := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq,←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hc (norm_nonneg v))) (norm_nonneg _)
  rw [Screen.level,Screen.level,add_sub_add_left_eq_sub]
  simpa only [T,v,ContinuousLinearMap.sub_apply,inner_sub_left,Complex.sub_re,
    Screen.mass] using hh

theorem relative (a : HeatSymbol) (hd : 0 < δ) (hu : δ ≤ 1/8) (ht : 0 < t)
    {F : Screen.Form} (hg : Screen.Lower a F t δ) (u : UnitTorusDomain) :
    Screen.level (pick hd hu a) F t u ≤ (17/16)*Screen.level a F t u := by
  have hh := difference _ _ F (cost hd hu ht a) u
  rw [show δ/16/t = 1/16 * (δ/t) by ring,mul_assoc] at hh
  linarith only [hh,hg u]

theorem compare_reading (a : HeatSymbol) (hd : 0 < δ) (hu : δ ≤ 1/8) (ht : 0 < t)
    {A : Readout.Hamiltonian} (hg : Screen.Lower a (Screen.form A) t δ)
    (S : Set UnitTorus) (p : UnitTorusL2) :
    Local.reading a A t S p ≤ 17/16 * Local.reading (pick hd hu a) A t S p := by
  rw [Local.reading,Local.reading,← mul_div_assoc]
  refine div_le_div_of_nonneg_right (csSup_le ⟨0,Local.zero a A t S p⟩ ?_) ht.le
  rintro _ ⟨u,h,rfl⟩
  have he := Local.test S p ht hd ((above hd hu a).lower ht hg)
    (Local.supported_smul h ((16/17:ℝ):ℂ))
  rw [Local.trial_scale] at he
  unfold Local.trial at he ⊢
  linarith only [he,relative a hd hu ht hg u]

theorem compare_zone (a : HeatSymbol) (hd : 0 < δ) (hu : δ ≤ 1/8) (ht : 0 < t)
    (q : Sample Z) {z : Z} (hg : Screen.Lower a (Screen.form (q.A z)) t δ)
    (v : Probes) {R H : ℝ} (hH : H ≤ 104) {y : UnitTorus}
    (h : Screen.rayleigh (pick hd hu a) (Screen.form (q.A z)) t (testing w y) < 6*δ ∧
      v.run q (pick hd hu a) t R z y < 2*H) :
    Screen.rayleigh a (Screen.form (q.A z)) t (testing w y) < 6*δ ∧
      v.run q a t R z y < 2*112 := by
  refine ⟨lt_of_not_ge (fun hh => not_le_of_gt h.1
    ((above hd hu a).ray ht (by positivity) hh)),?_⟩
  have h₀ : v.run q a t R z y ≤ 223 := by
    refine score_upper _ (fun k => ?_)
    exact (compare_reading a hd hu ht hg (testing R y) (v.p k y)).trans (by
      linarith only [h.2,hH,v.test q (pick hd hu a) t R (ω:=z) (y:=y) k])
  linarith only [h₀]

end Critical.Shield.Frozen

