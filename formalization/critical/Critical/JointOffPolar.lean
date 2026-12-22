import Critical.JointOffForm
import Critical.AlarmSlot
import Critical.JointOffKernels

/-! Stability of the localized polarization under errors of the
compressed quadratic forms. This only uses the two readings on
the smaller common testing ball. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 820000

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {t w δ R κ C γ ε : ℝ} {ht : 0 < t}
  {x y : UnitTorus} {A H : Hamiltonian} {S : Set UnitTorus}

theorem polar_stable (hd : 0 < δ) (hw : 0 < w) (he : 0 ≤ ε)
    (ga : Screen.Lower a (Screen.form A) (w^2) δ)
    (gh : Screen.Lower a (Screen.form H) (w^2) δ)
    (hf : FormError A H (w^2) ε S) (f g : UnitTorusL2)
    (hf₀ : ‖f‖ ≤ C) (hg₀ : ‖g‖ ≤ C) :
    |polarized a A w δ S f g - polarized a H w δ S f g| ≤ 8*ε*C^2/δ^2 := by
  have gp : Screen.Lower a (Screen.form A) (w^2) (2*δ/2) := by simpa using ga
  have gq : Screen.Lower a (Screen.form H) (w^2) (2*δ/2) := by simpa using gh
  have h (u : UnitTorusL2) (hu : ‖u‖ ≤ 2*C) :
      |Local.extended a A (w^2) (2*δ) S u - Local.extended a H (w^2) (2*δ) S u| ≤
        4*ε*(2*C)^2/δ^2 := by
    rw [Local.extended_eq S u (sq_pos_of_pos hw) (by positivity) gp,
      Local.extended_eq S u (sq_pos_of_pos hw) (by positivity) gq]
    exact (hf.read a u (sq_pos_of_pos hw) hd he ga gh).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hu 2) (by positivity)) (sq_nonneg _))
  have h₁ := h (f+g) ((norm_add_le _ _).trans (by linarith only [hf₀,hg₀]))
  have h₂ := h (f-g) ((norm_sub_le _ _).trans (by linarith only [hf₀,hg₀]))
  rw [polarized,polarized,← sub_div,sub_sub_sub_comm,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h₁ h₂))
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

def ham (p : Medium a d (w^2) δ) : Hamiltonian :=
  d.D + p.U.toLinearMap.comp UnitTorusDomain.subtype

def heat (ht : 0 < t) (p : Medium a d (w^2) δ) : Test :=
  ⟨fun z => (physicalHeatSmoothedKernel ht p.effective z).re,
    Complex.continuous_re.comp (continuous_physicalHeatSmoothedKernel ht p.effective)⟩

theorem response_stable (b : Sources a d w ht C γ)
    (hd : 0 < δ) (hw : 0 < w) (he : 0 ≤ ε) (p q : Medium a d (w^2) δ)
    (hf : FormError (ham p) (ham q) (w^2) ε (testing (48*(R*w)) x)) :
    |Alarm.response a d w δ ht x y R (ham p) - Alarm.response a d w δ ht x y R (ham q)| ≤
      8*C^2/δ^2*ε := by
  unfold Alarm.response
  split
  · rw [sub_self,abs_zero]; positivity
  rw [← mul_sub,sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_mul,
    abs_of_pos (pow_pos hw 6),abs_of_pos (pow_pos hw 2)]
  have hh := polar_stable hd hw he p.step.lower q.step.lower hf _ _ (b.base x) (b.base y)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
    (pow_nonneg hw.le 6)).trans_eq ?_
  field_simp
  ring

theorem approximate (b : Sources a d w ht C γ) (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ)
    (hk : 0 < κ) (p : Medium a d (w^2) δ) (hp : p.Localize κ) (hr : 0 < R) :
    |w^6 * heat ht p (x,y) - Alarm.response a d w δ ht x y R (ham p)| ≤
      entryCost δ C κ * Real.exp (-(min κ γ*(R/64))) := by
  rcases le_or_gt (R*w) (dist x y) with hy|hy
  · rw [Alarm.response.zero hy,sub_zero,abs_mul,abs_of_pos (pow_pos hw 6)]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (pow_nonneg hw.le 6)).trans
      ((b.outside hw hu hd hk p hp hr hy).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le))
  exact (b.inside hw hu hd hk p hp hr.le hy).trans
    (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (by linarith only [hr] : R/64 ≤ R) (lt_min hk b.rate).le)))
      (Real.exp_pos _).le (by unfold entryCost; positivity))

theorem difference (b : Sources a d w ht C γ) (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ)
    (hk : 0 < κ) (p q : Medium a d (w^2) δ) (hp : p.Localize κ) (hq : q.Localize κ)
    (hr : 0 < R) (he : 0 ≤ ε)
    (hf : FormError (ham p) (ham q) (w^2) ε (testing (48*(R*w)) x)) :
    w^6 * |heat ht p (x,y) - heat ht q (x,y)| ≤
      2*entryCost δ C κ * Real.exp (-(min κ γ*(R/64))) + 8*C^2/δ^2*ε := by
  have hp₁ := approximate (x := x) (y := y) b hw hu hd hk p hp hr
  have hq₁ := approximate (x := x) (y := y) b hw hu hd hk q hq hr
  have hh := response_stable (y := y) b hd hw he p q hf
  rw [← abs_of_pos (pow_pos hw 6),← abs_mul,mul_sub]
  rw [abs_le] at hp₁ hq₁ hh ⊢
  constructor <;> linarith only [hp₁,hq₁,hh]

end Critical.Shield.Alarm.OffBall.Collar

