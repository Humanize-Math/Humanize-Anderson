import PAM4D.WilsonActualProjectedCovariance
import PAM4D.WilsonMeanProjectionSource

/-!
# Damped actual covariance complement under the low Wilson caps
-/

open Function MeasureTheory Finset Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal Interval

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem taggedIntegralExpNegTwo_le {t : ℝ} : (∫ s in (0:ℝ)..t, Real.exp (-2*s)) ≤ 1/2 := by
  have hD (s : ℝ) : HasDerivAt (fun v => -(1/2)*Real.exp (-2*v)) (Real.exp (-2*s)) s := by
    convert ((((hasDerivAt_id s).const_mul (-2:ℝ)).exp).const_mul (-(1/2):ℝ)) using 1 <;>
      simp only [id_eq,mul_one] <;> ring
  have hI : IntervalIntegrable (fun s : ℝ => Real.exp (-2*s)) volume 0 t :=
    (by fun_prop : Continuous (fun s : ℝ => Real.exp (-2*s))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s) hI]
  simp only [mul_zero,Real.exp_zero,mul_one]
  linarith only [Real.exp_nonneg (-2*t)]

set_option maxHeartbeats 850000 in
set_option linter.unusedVariables false in
theorem taggedActualCovarianceComplement_rate {p : ℕ} (hp : 2 ≤ p) {ρ γ δ c : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hSmall : 2*δ*(Real.exp (2*γ))^2 ≤ c/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [Nonempty V] {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω:ℂ)) (hAM : StronglyMeasurable A)
      (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P)
      {u : ℂ} (hu : ‖u‖ = 1) (huSector : c ≤ u.re) (m : V → ℂ) (hm : ∀ i, 1 ≤ (m i*u).re)
      {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
      (M : ℕ) {ε T : ℝ} (hε : 0 < ε) (hερ : ε ≤ ρ) (hT₀ : 0 ≤ T) (hT : T < wilsonFullEnd ε ρ γ),
      let Y := wilsonLogArityCap (P := P) p hu (hc.trans_le huSector) m G Q M (ρ := ρ) (γ := γ) hε hδ A
      let Z := wilsonLogProjectedCap (P := P) p hu (hc.trans_le huSector) m G Q M (ρ := ρ) (γ := γ) hε hδ A
        (k := 2) (by decide)
      ∀ {h A₁ A₂ A₃ : ℝ}, 0 ≤ h → 0 ≤ A₁ → 0 ≤ A₂ → 0 ≤ A₃ →
      (∀ t ∈ Icc 0 T, Y 1 t ≤ ENNReal.ofReal (A₁*h) ∧ Y 2 t ≤ ENNReal.ofReal (A₂*h) ∧ Y 3 t ≤ ENNReal.ofReal (A₃*h^2)) →
      ∀ t ∈ Icc 0 T, Z t ≤ ENNReal.ofReal (C * (A₂*h*Real.exp (-2*t) + (A₃+2*A₁*A₂)*h^2)) := by
  obtain ⟨C₀,C₁,hC₀,hC₁,hV⟩ := wilsonActualProjectedCovarianceVolterra (P := P) hp hρ hρ₁ hγ hδ hc hc₁ hSmall
  obtain ⟨D,hD,hProj⟩ := wilsonEndpointRelativeZeroMass_anchoredNorm_le p hδ 3
  let C := max (C₀*D) C₁
  have hC : 0 ≤ C := hC₁.trans (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro V hV₀ hV₁ L hL₀ B hL W φ hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom u hu huSector m hm G Q hG hQ M ε T
    hε hερ hT₀ hT Y Z h A₁ A₂ A₃ hh h₁ h₂ h₃ hY t ht
  let huRe := hc.trans_le huSector
  have hZ := wilsonLogProjectedCap_real_regular (P := P) p M (k := 2) (by decide) hL W hφ hcφ hφM hB ξ hξ hVersion
    A hA hAM hMom hu huRe m hG hQ hε hρ hγ hδ hT
  have hZ₀ : Z 0 ≤ ENNReal.ofReal D * Y 2 0 := by
    let e := wilsonCanonicalEndpointOrder 2 (by decide)
    let r := wilsonLogRadius ε 0
    let X := wilsonLogSampleVertex hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A 0
    unfold Z wilsonLogProjectedCap
    apply iSup_le
    intro d
    let F (n : Fin 2 → Fin (M+1)) := wilsonSlotEndpointFamily (P := P) X d (fun v => (n v:ℕ))
    have hPoint (n : Fin 2 → Fin (M+1)) :
        aritySpatialScale r 2 * endpointAnchoredNorm r p (wilsonRelativeLift (wilsonRelativeZeroMass (δ*r^2)
          (wilsonEndpointRelativeProfile e (F n)))) ≤ ENNReal.ofReal D * wilsonSlotEndpointNorm (P := P) r p X d (fun v => (n v:ℕ)) := by
      have h := wilsonLogEndpointDensity_continuous_stationary_even hL W hφ hcφ hφM hB ξ hξ hVersion A hA
        hu huRe (m ∘ d) (fun v => hG (d v)) (fun v => hQ (d v)) (fun _ => M) (fun v => (n v:ℕ))
        (ρ := ρ) (γ := γ) hε hδ 0 0
      simpa only [wilsonSlotEndpointNorm,Fintype.card_fin,wilsonMeanProjection_cov_radius,one_mul] using
        hProj (n := 3) le_rfl (wilsonLogRadius_pos hε 0) e (F n) h.1 h.2.1
    refine (Finset.sum_le_sum (fun n _ => hPoint n)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_left' (le_iSup (fun d => ∑ n ∈ wilsonRetainedSlotDegrees (Fin 2) M,
      wilsonSlotEndpointNorm (P := P) r p X d (fun v => (n v:ℕ))) d) _
  have hZ₀' : (Z 0).toReal ≤ D*(A₂*h) := by
    have h := hZ₀.trans (mul_le_mul_left' (hY 0 ⟨le_rfl,hT₀⟩).2.1 (ENNReal.ofReal D))
    rw [← ENNReal.ofReal_mul hD] at h
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) h)
  let x (k : ℕ) (s : ℝ) := (Y k (wilsonClipClock T s)).toReal
  let J := 2*A₃*h^2 + 4*(A₁*h)*(A₂*h)
  have hClip (s : ℝ) (hs : s ∈ Icc 0 t) : t-s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1).trans ht.2⟩
  have hPoint (s : ℝ) (hs : s ∈ Icc 0 t) : 2*x 3 (t-s)+4*(x 1 (t-s)*x 2 (t-s)) ≤ J := by
    obtain ⟨a,b,c⟩ := hY (t-s) (hClip s hs)
    simp only [x,wilsonClipClock_eq (hClip s hs),J]
    have ha := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ A₁*h) a
    have hb := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ A₂*h) b
    have hc := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ A₃*h^2) c
    have hab := mul_le_mul ha hb (show 0 ≤ (Y 2 (t-s)).toReal from ENNReal.toReal_nonneg) (mul_nonneg h₁ hh)
    have hc' := mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)
    have hab' := mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℝ) ≤ 4)
    exact (add_le_add hc' hab').trans_eq (by ring)
  have hX (k : ℕ) : Continuous (x k) := by
    by_cases hk : k = 0
    · subst k
      simp only [x,Y,wilsonLogArityCap_zero,ENNReal.toReal_zero]
      exact continuous_const
    · have hYk := wilsonLogArityCap_real_regular (P := P) p M k ⟨0,Nat.pos_of_ne_zero hk⟩ hL W hφ hcφ hφM hB ξ hξ
        hVersion A hA hAM hMom hu huRe m hG hQ hε hρ hγ hδ hT
      exact hYk.1.comp_continuous (wilsonClipClock_continuous T) (wilsonClipClock_mem hT₀)
  have hSrc : (∫ s in (0:ℝ)..t, C₁*Real.exp (-2*s)*(2*x 3 (t-s)+4*(x 1 (t-s)*x 2 (t-s)))) ≤ C₁*J*(1/2) := by
    have hL₁ : Continuous (fun s => C₁*Real.exp (-2*s)*(2*x 3 (t-s)+4*(x 1 (t-s)*x 2 (t-s)))) := by
      have h₁' := hX 1
      have h₂' := hX 2
      have h₃' := hX 3
      fun_prop
    have hR₁ : Continuous (fun s : ℝ => (C₁*J)*Real.exp (-2*s)) := by fun_prop
    refine (intervalIntegral.integral_mono_on ht.1 (hL₁.intervalIntegrable _ _) (hR₁.intervalIntegrable _ _) ?_).trans ?_
    · intro s hs
      exact (mul_le_mul_of_nonneg_left (hPoint s hs) (by positivity)).trans_eq (by ring)
    · rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left taggedIntegralExpNegTwo_le (by dsimp [J]; positivity)
  have hVolterra := hV hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom hu huSector m hm hG hQ M hε hερ hT₀ hT t ht
  simp only [wilsonClipClock_eq ht,wilsonClipClock_eq (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT₀⟩)] at hVolterra
  have hBound : (Z t).toReal ≤ C*(A₂*h*Real.exp (-2*t)+(A₃+2*A₁*A₂)*h^2) := by
    refine hVolterra.trans ((add_le_add (mul_le_mul_of_nonneg_left hZ₀' (by positivity)) hSrc).trans ?_)
    change (C₀*Real.exp (-2*t))*(D*(A₂*h)) + C₁*J*(1/2) ≤ _
    have hE := mul_le_mul_of_nonneg_right (le_max_left (C₀*D) C₁) (show 0 ≤ A₂*h*Real.exp (-2*t) by positivity)
    have hS := mul_le_mul_of_nonneg_right (le_max_right (C₀*D) C₁) (show 0 ≤ (A₃+2*A₁*A₂)*h^2 by positivity)
    dsimp only [J,C] at *
    nlinarith only [hE,hS]
  have hZt : Z t ≠ ⊤ := hZ.2 t ht
  rw [← ENNReal.ofReal_toReal hZt]
  exact ENNReal.ofReal_le_ofReal hBound

end PAM4D
