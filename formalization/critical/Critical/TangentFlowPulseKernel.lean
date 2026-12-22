import Critical.ContactQuarterComparison
import Critical.AlarmMaskKernelRate

/-! Stability of the complex Gaussian-smoothed kernel in a cone. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Shield Shield.Alarm
open Shield.Alarm.OffBall.Collar Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 720000

variable {δ B : ℝ}

theorem pulse_near {α : ℝ} (ha₀ : 0 < α) (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C M b : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ 0 < b ∧
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht₀ : 0 < t), t = α*w^2 → 4*t ≤ 1 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {G : KineticMatrix} (hG : matrixCube G (1/8))
        (y : Contact Ω δ), y.a = matrixHeat G hG → y.S = w^2 →
      ∀ ω ν : Ω, Prepared (y.b.V ω) w B → Prepared (y.b.V ν) w B →
      ∀ {x z : UnitTorus} {R ε : ℝ}, dist x z ≤ R/256 → 0 ≤ ε →
      FormError (y.b.A ω) (y.b.A ν) (w^2) ε (testing (R/4) x) →
      w^6*‖physicalHeatSmoothedKernel ht₀ (y.field ω) (x,z) -
        physicalHeatSmoothedKernel ht₀ (y.field ν) (x,z)‖ ≤ C*Real.exp (-(b*(R/w))) + M*ε := by
  obtain ⟨κ,hκ,hl⟩ := matrix_localize hd hB
  obtain ⟨C,γ,hC,hγ,hc⟩ := diagonal_tail ha₀ α
  refine ⟨4*readingCost δ C κ,16*C^2/δ^2,min κ γ/256,
    by unfold readingCost; positivity,by positivity,by positivity,?_⟩
  intro w hw hu hπ t ht₀ ht₁ ht₂ Ω _ G hG y ha ht ω ν hp hq x z R ε hz he hf
  let p := y.medium hG ω ha ht
  let q := y.medium hG ν ha ht
  have hr : R/w/256*w = R/256 := by field_simp; ring
  have hv : testing (48*(R/w/256*w)) x ⊆ testing (R/4) x := by
    intro t h
    change dist t x ≤ 48*(R/w/256*w) at h
    rw [hr] at h
    change dist t x ≤ R/4
    linarith only [h,hz,dist_nonneg (x := x) (y := z)]
  have heq (ξ : Ω) : ham (y.medium hG ξ ha ht) = y.b.A ξ := y.principal_eq hG ha ξ
  have hh : FormError (ham p) (ham q) (w^2) ε (testing (48*(R/w/256*w)) x) := by
    rw [heq ω,heq ν]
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

theorem pulse_comparison {α H c : ℝ} (ha₀ : 0 < α) (hd : 0 < δ) (hB : 0 ≤ B) (hH : 0 < H) (h : 0 < c) :
    ∃ D b : ℝ, 0 < D ∧ 0 < b ∧
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht₀ : 0 < t), t = α*w^2 → 4*t ≤ 1 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {G : KineticMatrix} (hG : matrixCube G (1/8))
        (y : Contact Ω δ), y.a = matrixHeat G hG → y.S = w^2 →
      ∀ ω ν : Ω, Prepared (y.b.V ω) w B → Prepared (y.b.V ν) w B →
      ∀ {x z : UnitTorus} {R : ℝ}, 0 ≤ R →
      FormError (y.b.A ω) (y.b.A ν) (w^2) (H*Real.exp (-(c*(R/w)))) (testing (R/4) x) →
      w^6*‖physicalHeatSmoothedKernel ht₀ (y.field ω) (x,z) -
        physicalHeatSmoothedKernel ht₀ (y.field ν) (x,z)‖ ≤ D*Real.exp (-(b*(R/w))) := by
  obtain ⟨C,M,b,hC,hM,hb,hn⟩ := pulse_near ha₀ hd hB
  obtain ⟨A,a,hA,ha,hf⟩ := Mass.kernel_exponential ha₀ hd hB
  let s := min (min b c) (a/256)
  have hs : 0 < s := by unfold s; positivity
  refine ⟨C+M*H+(2*A+1),s,by positivity,hs,?_⟩
  intro w hw hu hπ t ht₀ ht₁ ht₂ Ω _ G hG y hy ht ω ν hp hq x z R hr he
  have hh : 0 ≤ R/w := by positivity
  by_cases hx : dist x z ≤ R/256
  · have hv := hn hw hu hπ ht₀ ht₁ ht₂ hG y hy ht ω ν hp hq hx (by positivity) he
    have hu' {r : ℝ} (hle : s ≤ r) : Real.exp (-(r*(R/w))) ≤ Real.exp (-(s*(R/w))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hle hh))
    refine hv.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le))
    rw [add_mul,← mul_assoc M]
    exact add_le_add (mul_le_mul_of_nonneg_left (hu' ((min_le_left _ _).trans
      (min_le_left _ _))) hC) (mul_le_mul_of_nonneg_left (hu' ((min_le_left _ _).trans
      (min_le_right _ _))) (by positivity))
  · have h₁ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (not_le.mp hx).le hw.le) ha.le
    have h₂ := mul_le_mul_of_nonneg_right (show s ≤ a/256 from min_le_right _ _) hh
    rw [show a * (R/256/w) = a/256 * (R/w) by ring] at h₁
    have h₃ : Real.exp (-a*(dist x z/w)) ≤ Real.exp (-(s*(R/w))) :=
      Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg (h₂.trans h₁))
    have hv (u : Ω) (h' : Prepared (y.b.V u) w B) :
        w^6*‖physicalHeatSmoothedKernel ht₀ (y.field u) (x,z)‖ ≤ A*Real.exp (-(s*(R/w))) := by
      refine (mul_le_mul_of_nonneg_left (hf hw hu hπ ht₀ ht₁ ht₂ hG (y.medium hG u hy ht) h' x z)
        (by positivity : 0 ≤ w^6)).trans ?_
      rw [← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 6 hw.ne')]
      exact mul_le_mul_of_nonneg_left h₃ hA
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ w^6)).trans ?_
    rw [mul_add]
    refine (add_le_add (hv ω hp) (hv ν hq)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [hC,mul_nonneg hM hH.le]) (Real.exp_pos _).le

end Critical.Trajectory.FirstContact.Contact


