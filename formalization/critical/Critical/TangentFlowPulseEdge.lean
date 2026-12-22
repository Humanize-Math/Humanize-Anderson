import Critical.ContactQuarterComparison
import Critical.AlarmMaskKernelRate

/-! Exponential suppression between distinct screened resolvents whose potentials agree locally. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Shield Shield.Alarm
open Shield.Alarm.OffBall.Collar Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 720000

variable {δ B : ℝ}

private theorem near_cut {α : ℝ} (ha₀ : 0 < α) (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C M b : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ 0 < b ∧
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht₀ : 0 < t), t = α*w^2 → 4*t ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
        (p q : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ),
      Prepared p.U w B → Prepared q.U w B →
      ∀ {x z : UnitTorus} {R ε : ℝ}, dist x z ≤ R/256 → 0 ≤ ε →
      FormError (ham p) (ham q) (w^2) ε (testing (R/4) x) →
      w^6*‖physicalHeatSmoothedKernel ht₀ p.effective (x,z) -
        physicalHeatSmoothedKernel ht₀ q.effective (x,z)‖ ≤ C*Real.exp (-(b*(R/w))) + M*ε := by
  obtain ⟨κ,hκ,hl⟩ := matrix_localize hd hB
  obtain ⟨C,γ,hC,hγ,hc⟩ := diagonal_tail ha₀ α
  refine ⟨4*readingCost δ C κ,16*C^2/δ^2,min κ γ/256,
    by unfold readingCost; positivity,by positivity,by positivity,?_⟩
  intro w hw hu hπ t ht₀ ht₁ ht₂ G hG p q hp hq x z R ε hz he hf
  have hr : R/w/256*w = R/256 := by field_simp; ring
  have hv : testing (48*(R/w/256*w)) x ⊆ testing (R/4) x := by
    intro t h
    change dist t x ≤ 48*(R/w/256*w) at h
    rw [hr] at h
    change dist t x ≤ R/4
    linarith only [h,hz,dist_nonneg (x := x) (y := z)]
  have hh : FormError (ham p) (ham q) (w^2) ε (testing (48*(R/w/256*w)) x) := by
    exact fun f h => hf f (h.mono fun _ h' h₀ => h' (fun h₁ => h₀ (hv h₁)))
  let f (z : UnitTorus) := diagonal (matrixHeat G hG) (matrixKinetic G hG) (w^2)
      (physicalHeatDomain ht₀ z)
  have he₀ (z : UnitTorus) :
      ‖f z‖ ≤ C/w^4 ∧ ∀ R : ℝ, 0 ≤ R → Close (f z) z (R*w) (C/w^4*Real.exp (-(γ*R))) := by
    simpa only [f,inv_pow,← div_eq_mul_inv] using hc hw hu hπ ht₀ ht₁.ge ht₁.le ht₂ hG z
  have he₁ : LocalRows f w C γ := by
    refine ⟨fun z => (he₀ z).1,fun z r => ?_⟩
    by_cases hr : 0 ≤ r
    · exact (he₀ z).2 _ hr
    · refine close_of_inside (g := 0) ?_ ?_
      · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with v hv
        exact fun _ => hv
      · rw [sub_zero]
        exact (he₀ z).1.trans (le_mul_of_one_le_right (by positivity)
          (Real.one_le_exp_iff.mpr (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
            hγ.le (not_le.mp hr).le))))
  have ht' := close_response hw hu hd hκ hγ he p q (hl hw hu hπ hG p hp)
    (hl hw hu hπ hG q hq) hh he₁ (hz.trans_eq hr.symm)
  let X := physicalHeatDomain ht₀ x
  let Z := physicalHeatDomain ht₀ z
  change w^6*‖⟪(X:UnitTorusL2),p.effective Z⟫_ℂ -
    ⟪(X:UnitTorusL2),q.effective Z⟫_ℂ‖ ≤ _
  rw [p.formula,q.formula,p.solve,q.solve,inner_sub_left,inner_sub_left,
    sub_sub_sub_cancel_right,p.R_symm,q.R_symm,
    show min κ γ/256*(R/w) = min κ γ*(R/w/256) by ring]
  exact ht'


theorem covered_edge {α : ℝ} (ha₀ : 0 < α) (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ D b : ℝ, 0 < D ∧ 0 < b ∧
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht₀ : 0 < t), t = α*w^2 → 4*t ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
        (p q : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ),
      Prepared p.U w B → Prepared q.U w B →
      ∀ (x z : UnitTorus),
      let X := w^6*‖physicalHeatSmoothedKernel ht₀ p.effective (x,z) -
        physicalHeatSmoothedKernel ht₀ q.effective (x,z)‖
      X ≤ D ∧ ∀ {R : ℝ}, 0 ≤ R →
        (∀ f, Screen.Supported f (testing R x) →
          p.U (f:UnitTorusL2) = q.U (f:UnitTorusL2)) → X ≤ D*Real.exp (-(b*(R/w))) := by
  obtain ⟨C,M,b,hC,_,hb,hn⟩ := near_cut ha₀ hd hB
  obtain ⟨A,a,hA,ha,hf⟩ := Mass.kernel_exponential ha₀ hd hB
  let s := min b (a/256)
  have hs : 0 < s := by unfold s; positivity
  refine ⟨C+2*A+1,s,by positivity,hs,?_⟩
  intro w hw hu hπ t ht₀ ht₁ ht₂ G hG p q hp hq x z X
  have hh : X ≤ 2*A*Real.exp (-a*(dist x z/w)) := by
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ w^6)).trans ?_
    have he (u : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ)
        (hp' : Prepared u.U w B) :
        w^6*‖physicalHeatSmoothedKernel ht₀ u.effective (x,z)‖ ≤
          A*Real.exp (-a*(dist x z/w)) := by
      refine (mul_le_mul_of_nonneg_left (hf hw hu hπ ht₀ ht₁ ht₂ hG u hp' x z)
        (by positivity : 0 ≤ w^6)).trans_eq ?_
      rw [← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 6 hw.ne')]
    rw [mul_add,two_mul,add_mul]
    exact add_le_add (he p hp) (he q hq)
  have hD : 2*A ≤ C+2*A+1 := by linarith only [hC]
  constructor
  · exact hh.trans ((mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [ha])
        (by positivity)))).trans hD)
  intro R hr h
  by_cases hx : dist x z ≤ R/256
  · have he : FormError (ham p) (ham q) (w^2) 0 (testing (R/4) x) := by
      intro f hf'
      have hs' : Screen.Supported f (testing R x) := by
        exact hf'.mono fun _ H h' => H (fun h'' => h' ((show testing (R/4) x ⊆ testing R x
          from Metric.closedBall_subset_closedBall (by linarith only [hr])) h''))
      have hu' : ham p f = ham q f := by
        change (matrixKinetic G hG).D f + p.U f = (matrixKinetic G hG).D f + q.U f
        rw [h _ hs']
      rw [Screen.form,Screen.form,hu',sub_self,abs_zero,mul_zero,zero_mul]
    have h₁ := hn hw hu hπ ht₀ ht₁ ht₂ hG p q hp hq hx le_rfl he
    rw [mul_zero,add_zero] at h₁
    exact h₁.trans (mul_le_mul (by linarith only [hA])
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (min_le_left _ _) (by positivity)))) (Real.exp_pos _).le (by positivity))
  · have h₁ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (not_le.mp hx).le hw.le) ha.le
    have h₂ := mul_le_mul_of_nonneg_right (show s ≤ a/256 from min_le_right _ _)
      (div_nonneg hr hw.le)
    rw [show a * (R/256/w) = a/256 * (R/w) by ring] at h₁
    exact hh.trans (mul_le_mul hD (Real.exp_le_exp.mpr
      (by rw [neg_mul]; exact neg_le_neg (h₂.trans h₁))) (Real.exp_pos _).le (by positivity))

end Critical.Trajectory.FirstContact.Contact

