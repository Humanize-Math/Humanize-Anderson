import Critical.DecayRitz
import Critical.DecayCap
import Critical.DecayUniform

/-! Uniform compression of arbitrary localized probes, with the
exponential cost of the correction kernel exposed separately. -/
noncomputable section
namespace Critical.Decay
open FixedMass PAM4D MeasureTheory Modes Readout Shield
open scoped FixedMass ComplexConjugate InnerProductSpace ContDiff ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 590000

variable {w β B b δ κ K : ℝ} {a : RealAxis.HeatSymbol} {z : UnitTorus}

def KernelCost (a : RealAxis.HeatSymbol) (w β B : ℝ) : Prop :=
  ∀ {ψ : C(UnitTorus,ℝ)} {k : ℝ}, Gauge ψ k → 4*k*w ≤ β →
    Cost (Screen.corr a (w^2)) ψ (k^2*B)

theorem iso_cost :
    ∃ β B : ℝ, 0 < β ∧ 0 ≤ B ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      KernelCost Screen.iso w β B := by
  obtain ⟨l,M,hl,hM,he⟩ := free_cost
  refine ⟨l,8*M,hl,by positivity,?_⟩
  intro w hw h₁ hπ ψ k g hk
  rw [Screen.corr_iso (pow_pos hw 2),show k^2*(8*M) = 8*k^2*M by ring]
  exact he hw h₁ hπ g hk

private theorem smaller (z x : UnitTorus) (hw : 0 < w) (h₁ : w ≤ 1)
    (hb : 0 < b) (hκ : κ ≤ b) : screeningDistanceWeight z w κ x ≤
      screeningDistanceWeight z w b x := by
  have he := (screeningDistanceWeight_bounds z x hw h₁ hb.le).1
  have hn : 0 ≤ screeningDistanceWeight z w b x := le_trans (by positivity) he
  have hid : screeningDistanceWeight z w κ x = κ/b*screeningDistanceWeight z w b x := by
    simp only [screeningDistanceWeight,ContinuousMap.coe_mk]
    rw [← mul_assoc,show κ/b*(b/w) = κ/w by field_simp]
  rw [hid]
  exact mul_le_of_le_one_left hn ((div_le_one hb).mpr hκ)

private theorem source (hw : 0 < w) (h₁ : w ≤ 1) (hb : 0 < b) (hκ : κ ≤ b)
    (p : UnitTorusL2) (hp : ‖weight (screeningDistanceWeight z w b) p‖ ≤ K)
    (R : ℝ) :
    ‖weight (shell z w κ R) p‖ ≤ Real.exp (1-(2*κ/3)*(R/w))*K := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight (shell z w κ R)) p,
    torusMultiplication_coe (unitTorusExponentialWeight (screeningDistanceWeight z w b)) p]
    with x h₀ h₂
  rw [weight,weight,h₀,h₂,norm_mul,norm_mul]
  change ‖(Real.exp (shell z w κ R x):ℂ)‖ * ‖p x‖ ≤
    _ * (‖(Real.exp (screeningDistanceWeight z w b x):ℂ)‖ * ‖p x‖)
  rw [Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le,← mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  exact (cap_bound (screeningDistanceWeight z w κ x - (2*κ/3)*(R/w))).trans
    (by linarith only [smaller z x hw h₁ hb hκ])

private theorem small {A : ℝ} (hd : 0 < δ) (hB : 0 ≤ B) (hb : 0 < b)
    (hβ : 0 < β) (hA : 0 ≤ A) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ b ∧
      4*A*κ ≤ min β 1 ∧ (A*κ)^2*(6+B+B) ≤ δ/2 := by
  let c := min β 1 / (4*A+1)
  let d := Real.sqrt (δ/(2*(A^2*(6+B+B)+1)))
  let κ := min (min c d) b
  have hc : 0 < c := by unfold c; positivity
  have hs : 0 < d := by unfold d; positivity
  have hk : 0 < κ := lt_min (lt_min hc hs) hb
  have he : κ*(4*A+1) ≤ min β 1 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_left _ b).trans (min_le_left c d))
  have hl := pow_le_pow_left₀ hk.le ((min_le_left _ b).trans (min_le_right c d)) 2
  rw [show d^2 = δ/(2*(A^2*(6+B+B)+1)) from Real.sq_sqrt (by positivity)] at hl
  have hm := (le_div_iff₀ (by positivity)).mp hl
  exact ⟨κ,hk,min_le_right _ _,by linarith only [he,hk],by nlinarith only [hm,sq_nonneg κ]⟩

private theorem shell_error {Z : Type*} [MeasurableSpace Z] (s : Sample Z) (z₀ : Z)
    {G : KineticMatrix} (hG : matrixCube G (1/8)) (href : s.ref.D = (matrixKinetic G hG).D)
    (hV : Prepared (s.V z₀) w B) (ha : KernelCost a w β B)
    {ψ : C(UnitTorus,ℝ)} {k : ℝ} (hψ : Gauge ψ k) (hle : 4*k*w ≤ min β 1)
    (hsmall : k^2*(6+B+B) ≤ δ/2/w^2) :
    Error (Local.op a (s.A z₀) (w^2)) ψ (δ/2/w^2) := by
  have hid := kinetic hG hψ.smooth hψ.nonneg hψ.jet
  rw [← href] at hid
  have he : Error (s.A z₀) ψ (6*k^2+k^2*B) :=
    hid.add (hV hψ (hle.trans (min_le_right _ _))) (s.symm z₀) (s.apply z₀)
  have hs (u v : UnitTorusL2) :
      ⟪Screen.corr a (w^2) u,v⟫_ℂ = ⟪u,Screen.corr a (w^2) v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,LocalAverage.corr_self]
  have h := he.add (ha hψ (hle.trans (min_le_left _ _))) hs (Local.op_apply a (s.A z₀) (w^2))
  exact h.mono (by linarith only [hsmall])

theorem ritz_uniform (hd : 0 < δ) (hB : 0 ≤ B) (hb : 0 < b) (hβ : 0 < β) (K : ℝ) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 →
    ∀ {Z : Type*} [MeasurableSpace Z] (s : Sample Z) (z₀ : Z)
      {G : KineticMatrix} (hG : matrixCube G (1/8)),
      s.ref.D = (matrixKinetic G hG).D → Prepared (s.V z₀) w B →
      ∀ a : RealAxis.HeatSymbol, KernelCost a w β B →
        Screen.Lower a (Screen.form (s.A z₀)) (w^2) δ →
      ∀ (y : UnitTorus) (p : UnitTorusL2), ‖weight (screeningDistanceWeight y w b) p‖ ≤ K →
      ∀ R H : ℝ, Local.Ritz a (s.A z₀) (w^2) (C*Real.exp (-d*(R/w)))
        (testing (min R H) y) (testing H y) p := by
  obtain ⟨A,hA,hg⟩ := shell_gauge
  obtain ⟨κ,hκ,hb',h₀,h₂⟩ := small hd hB hb hβ hA
  refine ⟨2*Real.exp 2*K^2/δ + 1,4*κ/3,by positivity,by positivity,?_⟩
  intro w hw h₁ Z _ s z₀ G hG href hV a ha hgap y p hp R H
  rcases le_total R H with hr|hr
  · rw [min_eq_left hr]
    have hl : 4*(A*κ/w)*w ≤ min β 1 := by
      rw [show 4*(A*κ/w)*w = 4*A*κ by field_simp; ring]
      exact h₀
    have hu : (A*κ/w)^2*(6+B+B) ≤ δ/2/w^2 := by
      rw [div_pow,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h₂ (sq_nonneg _)
    have he := shell_error s z₀ hG href hV ha (hg y hw hκ.le R) hl hu
    refine ritz _ hd (pow_pos hw 2) (shell_smooth y hw κ R)
      (fun x hx => shell_zero y hw h₁ hκ.le R x (lt_of_not_ge (fun hh =>
        hx (Metric.mem_closedBall.mpr hh)))) (s.symmetric z₀) hgap he ?_
    have h := pow_le_pow_left₀ (norm_nonneg _) (source hw h₁ hb hb' p hp R) 2
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
      hd.le).trans ?_
    rw [mul_pow,← Real.exp_nat_mul,show (2:ℕ)*(1-(2*κ/3)*(R/w)) =
      (2:ℝ)+(-(4*κ/3))*(R/w) by push_cast; ring,Real.exp_add]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (a := 2*Real.exp 2*K^2/δ) zero_le_one) (Real.exp_pos _).le)
    ring
  · rw [min_eq_right hr]
    intro u hu _
    exact ⟨u,hu,le_add_of_nonneg_right (by positivity)⟩

end Critical.Decay

