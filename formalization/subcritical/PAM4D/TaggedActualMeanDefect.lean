import PAM4D.TaggedRetainedPhysicalFlow

/-!
# The physical diagonal contribution to the backward mean defect
-/

open Filter Function MeasureTheory Set

noncomputable section

namespace PAM4D

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- Exact scalar source for the backward mean after subtracting the
mass of its incident covariance diagonal. -/
def taggedActualMeanDefectSource (L s : ℝ) (m : ℂ) (a b bdot R : A) : A :=
  let c : ℝ := (16 * Real.pi^2)⁻¹
  let q := Complex.exp (-m * (s:ℂ))
  (q*(taggedHeatJ L s:ℂ) - (2*c:ℝ)) • b + R + (2*q) • (a*a) + c • bdot

theorem taggedActualMeanDefect_hasDerivAt (L s : ℝ) (m : ℂ) (a b : ℝ → A) (bdot R : A)
    {t : ℝ}
    (ha : HasDerivAt a ((2:ℝ) • a t + (2*Complex.exp (-m * (s:ℂ))) • (a t*a t) +
      (Complex.exp (-m * (s:ℂ))*(taggedHeatJ L s:ℂ)) • b t + R) t)
    (hb : HasDerivAt b bdot t) :
    let c : ℝ := (16 * Real.pi^2)⁻¹
    let ζ (v : ℝ) := a v+c • b v
    HasDerivAt ζ ((2:ℝ) • ζ t + taggedActualMeanDefectSource L s m (a t) (b t) bdot R) t := by
  intro c ζ
  have h := ha.add (hb.const_smul c)
  convert h using 1
  unfold taggedActualMeanDefectSource
  dsimp only [ζ,c]
  rw [sub_smul,smul_add,smul_smul]
  have he (d : ℝ) (x : A) : (d:ℂ) • x = d • x := by
    change (algebraMap ℝ ℂ d) • x = d • x
    exact algebraMap_smul ℂ d x
  simp only [he]
  abel

theorem taggedActualMeanDiagonalCoefficient_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L s : ℝ}, 1 ≤ L → 0 < s → s ≤ 1/2 →
      ∀ {m : ℂ}, 0 ≤ m.re → ∀ {B : ℝ}, ‖m‖ ≤ B →
      ‖Complex.exp (-m*(s:ℂ))*(taggedHeatJ L s:ℂ) - (2*(16*Real.pi^2)⁻¹:ℝ)‖ ≤
        C * (min 2 (B*s) + Real.exp (-(1/16*L^2/s))) := by
  obtain ⟨C,hC,hLoop⟩ := taggedHeatIJ_error
  let c : ℝ := (16*Real.pi^2)⁻¹
  let J := 2*c
  refine ⟨C+|J|,by positivity,?_⟩
  intro L s hL hs hs₁ m hm B hB
  let q := Complex.exp (-m*(s:ℂ))
  have hq : ‖q‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff]
    simpa [q,Complex.mul_re,neg_mul] using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm) hs.le
  have hM : ‖q-1‖ ≤ min 2 (B*s) :=
    (heatMass_perturbation hm hs.le).trans (min_le_min_left _ (mul_le_mul_of_nonneg_right hB hs.le))
  have hJ : (8*Real.pi^2)⁻¹ = J := by dsimp [J,c]; field_simp [Real.pi_ne_zero]; ring
  have hExp : Real.exp (-L^2/(16*s)) = Real.exp (-(1/16*L^2/s)) := by congr 1; ring
  have hD := (hLoop hL hs hs₁).2
  rw [hJ,hExp] at hD
  change ‖q*(taggedHeatJ L s:ℂ)-(J:ℂ)‖ ≤ _
  rw [show q*(taggedHeatJ L s:ℂ)-(J:ℂ) = q*((taggedHeatJ L s:ℂ)-(J:ℂ))+(q-1)*(J:ℂ) by ring]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ 1 * (C*Real.exp (-(1/16*L^2/s))) + min 2 (B*s)*|J| := add_le_add
      (mul_le_mul hq hD (abs_nonneg _) zero_le_one) (mul_le_mul_of_nonneg_right hM (abs_nonneg _))
    _ ≤ _ := by
      have hB₀ : 0 ≤ B := (norm_nonneg m).trans hB
      nlinarith only [mul_nonneg hC (le_min (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg hB₀ hs.le)),
        mul_nonneg (abs_nonneg J) (Real.exp_nonneg (-(1/16*L^2/s)))]

/-- Quantitative backward source from the actual diagonal loop and the
projected complementary upward mass. This is the short-clock estimate
before applying the terminal-value integral. -/
theorem taggedActualMeanDefectSource_bound {C₁ C₂ C₃ C₄ : ℝ}
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (h₃ : 0 ≤ C₃) (h₄ : 0 ≤ C₄) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {L s t h B : ℝ}, 1 ≤ L → 0 < s → s ≤ 1/2 → 0 ≤ h →
      ∀ {m : ℂ}, 0 ≤ m.re → ‖m‖ ≤ B → ∀ {a b bdot R : A},
      ‖a‖ ≤ C₁*h → ‖b‖ ≤ C₂*h → ‖bdot‖ ≤ C₃*h^2 → ‖R‖ ≤ C₄*h*(Real.exp (-2*t)+h) →
      ‖taggedActualMeanDefectSource L s m a b bdot R‖ ≤ K*h*
        (Real.exp (-2*t)+min 2 (B*s)+Real.exp (-(1/16*L^2/s))+h) := by
  obtain ⟨C,hC,hCoeff⟩ := taggedActualMeanDiagonalCoefficient_bound
  let c : ℝ := (16 * Real.pi^2)⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let K := C*C₂+C₄+2*C₁^2+c*C₃
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro L s t h B hL hs hs₁ hh m hm hB a b bdot R ha hb hbd hR
  let q := Complex.exp (-m*(s:ℂ))
  let D := Real.exp (-2*t)
  let E := min 2 (B*s)+Real.exp (-(1/16*L^2/s))
  have hD : 0 ≤ D := Real.exp_nonneg _
  have hE : 0 ≤ E := add_nonneg (le_min (by norm_num) (mul_nonneg ((norm_nonneg m).trans hB) hs.le)) (Real.exp_nonneg _)
  have hq : ‖q‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff]
    simpa [q,Complex.mul_re,neg_mul] using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm) hs.le
  have hDiag : ‖(q*(taggedHeatJ L s:ℂ)-(2*c:ℝ)) • b‖ ≤ (C*C₂)*h*E := by
    rw [norm_smul]
    have h := hCoeff hL hs hs₁ hm hB
    exact (mul_le_mul h hb (norm_nonneg _) (mul_nonneg hC hE)).trans_eq (by ring)
  have hSq : ‖(2*q) • (a*a)‖ ≤ 2*C₁^2*h^2 := by
    rw [norm_smul,norm_mul,Complex.norm_two]
    calc
      _ ≤ (2*1)*(C₁*h*(C₁*h)) := mul_le_mul
        (mul_le_mul_of_nonneg_left hq (by positivity))
        ((norm_mul_le a a).trans (mul_le_mul ha ha (norm_nonneg _) (mul_nonneg h₁ hh)))
        (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hDot : ‖c • bdot‖ ≤ c*C₃*h^2 := by
    rw [norm_smul,Real.norm_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left hbd hc).trans_eq (by ring)
  calc
    _ ≤ (C*C₂)*h*E + C₄*h*(D+h) + 2*C₁^2*h^2 + c*C₃*h^2 := by
      unfold taggedActualMeanDefectSource
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hDiag hR)) hSq)) hDot)
    _ ≤ K*h*(D+E+h) := by
      have hAll (x : ℝ) (hx : 0 ≤ x) (y : ℝ) (hy : y ≤ D+E+h) : x*h*y ≤ x*h*(D+E+h) :=
        mul_le_mul_of_nonneg_left hy (mul_nonneg hx hh)
      have hE' : E ≤ D+E+h := by linarith
      have hD' : D+h ≤ D+E+h := by linarith
      have hH' : h ≤ D+E+h := by linarith
      have hh' := add_le_add (add_le_add (add_le_add
        (hAll (C*C₂) (mul_nonneg hC h₂) E hE') (hAll C₄ h₄ (D+h) hD'))
        (hAll (2*C₁^2) (by positivity) h hH')) (hAll (c*C₃) (by positivity) h hH')
      dsimp [K]
      convert hh' using 1 <;> ring
    _ = _ := by dsimp [D,E]; ring

set_option maxHeartbeats 670000 in
/-- From the projected physical mean equation and the complementary
covariance bound, derive the time-integrated mean defect used in the
short covariance residual. -/
theorem taggedActualMeanDefect_short_integral [CompleteSpace A] {C₁ C₂ C₃ C₄ : ℝ}
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (h₃ : 0 ≤ C₃) (h₄ : 0 ≤ C₄) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {L ε T h B D : ℝ}, 1 ≤ L → 0 < ε → 0 ≤ T → 0 ≤ h → 0 ≤ B →
      ε^2*Real.exp (2*T) ≤ 1/2 →
      ∀ {m : ℂ}, 0 ≤ m.re → ‖m‖ ≤ B → ∀ (a b bdot R : ℝ → A),
      Continuous a → Continuous b → Continuous bdot → Continuous R →
      let s (t : ℝ) := ε^2*Real.exp (2*t)
      let ζ (t : ℝ) := a t+(16 * Real.pi^2)⁻¹ • b t
      (∀ t ∈ Icc 0 T, HasDerivAt a ((2:ℝ) • a t+(2*Complex.exp (-m*(s t:ℂ))) • (a t*a t)+
        (Complex.exp (-m*(s t:ℂ))*(taggedHeatJ L (s t):ℂ)) • b t+R t) t) →
      (∀ t ∈ Icc 0 T, HasDerivAt b (bdot t) t) →
      (∀ t ∈ Icc 0 T, ‖a t‖ ≤ C₁*h ∧ ‖b t‖ ≤ C₂*h ∧ ‖bdot t‖ ≤ C₃*h^2 ∧
        ‖R t‖ ≤ C₄*h*(Real.exp (-2*t)+h)) → ‖ζ T‖ ≤ D*h →
      (∫ t in (0:ℝ)..T, ‖ζ t‖) ≤ h*(D+K*(17/2+2*Real.log (2+B)+T*h))/2 := by
  obtain ⟨K,hK,hForcing⟩ := taggedActualMeanDefectSource_bound (A := A) h₁ h₂ h₃ h₄
  refine ⟨K,hK,?_⟩
  intro L ε T h B D hL hε hT hh hB hSmall m hm hmB a b bdot R ha hb hbd hR s ζ haD hbD hCaps hEnd
  letI : Fact (0 < L) := ⟨zero_lt_one.trans_le hL⟩
  let f (t : ℝ) := taggedActualMeanDefectSource L (s t) m (a t) (b t) (bdot t) (R t)
  have hs : Continuous s := by dsimp [s]; fun_prop
  have hs₀ (t : ℝ) : 0 < s t := by dsimp [s]; positivity
  have hJ : Continuous (fun t => taggedHeatJ L (s t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (taggedHeatJ_continuousAt L (hs₀ t)).comp hs.continuousAt
  have hf : Continuous f := by
    unfold f taggedActualMeanDefectSource
    dsimp only
    fun_prop
  have hBound (t : ℝ) (ht : t ∈ Icc 0 T) : s t ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ht.2])) (sq_nonneg _)).trans hSmall
  have hI := taggedMeanDefect_physicalIntegral (A := A) (ζ := ζ) (f := f) (c := 1/16)
    hε hT (by norm_num) hL hB hh hK (hSmall.trans (by norm_num)) hf
    (fun t ht => taggedActualMeanDefect_hasDerivAt L (s t) m a b (bdot t) (R t) (haD t ht) (hbD t ht)) hEnd
    (fun t ht => hForcing hL (hs₀ t) (hBound t ht) hh hm hmB (hCaps t ht).1 (hCaps t ht).2.1
      (hCaps t ht).2.2.1 (hCaps t ht).2.2.2)
  exact hI.trans_eq (by ring)

end PAM4D
