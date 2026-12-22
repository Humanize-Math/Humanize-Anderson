import PAM4D.WilsonSectorClock
import PAM4D.AngledWilsonConnectorNorm

/-!
# Uniform compact-torus connector for a positive sector damping rate
-/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace PAM4D

def compactTorusSectorWilsonConnector (L : ℝ) [Fact (0 < L)]
    (ρ γ δ a s : ℝ) (u m : ℂ) (z : PAMTorus L) : ℂ :=
  let r := wilsonSectorRadius ρ γ a s
  let θ := u * (s : ℂ) - (2 * δ * r^2 : ℝ)
  let amp := (wilsonSectorJacobian ρ γ a s : ℂ) * Complex.exp (-((m*u)*(s:ℂ)))
  u * amp * compactTorusComplexHeat4 L θ z

theorem wilsonSectorRadius_tail_bounds {ρ γ a s : ℝ} (hρ : 0 < ρ) (hγ : 0 ≤ γ)
    (ha : 0 < a) (hs : ρ^2 < s) :
    ρ ≤ wilsonSectorRadius ρ γ a s ∧
      wilsonSectorRadius ρ γ a s ≤ Real.exp (2*γ/a) * ρ := by
  rw [wilsonSectorRadius_tail ha hs]
  have hCoeff : 0 ≤ 2*γ/a := by positivity
  have hExp₁ : Real.exp (-a*s/2) ≤ Real.exp (-a*ρ^2/2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hs.le)]
  have hExp₂ : Real.exp (-a*ρ^2/2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _)) (by norm_num))
  constructor
  · conv_lhs => rw [← mul_one ρ]
    exact mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr
      (mul_nonneg hCoeff (sub_nonneg.mpr hExp₁))) hρ.le
  · rw [mul_comm _ ρ]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hρ.le
    conv_rhs => rw [← mul_one (2*γ/a)]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-a*s/2)]) hCoeff

theorem wilsonSectorAmplitude_bounds {ρ γ a s : ℝ} (hγ : 0 < γ) (ha : 0 < a)
    (hs : 0 < s) {u m : ℂ} (hu : ‖u‖ = 1) (hm : a ≤ (m*u).re) :
    let c := u * ((wilsonSectorJacobian ρ γ a s : ℂ) * Complex.exp (-((m*u)*(s:ℂ))))
    (s ≤ ρ^2 → ‖c‖ ≤ 2*s) ∧ (ρ^2 < s → ‖c‖ ≤ γ⁻¹ * Real.exp (-a*s/2)) := by
  have hRe : (-((m*u)*(s:ℂ))).re = -(m*u).re * s := by simp [Complex.mul_re]; ring
  simp only [norm_mul,hu,one_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,hRe]
  constructor
  · intro h
    rw [wilsonSectorJacobian_eq ha, if_pos h, abs_of_nonneg (by positivity)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (ha.le.trans hm)) hs.le)) (show 0 ≤ 2*s by positivity)
  · intro h
    rw [wilsonSectorJacobian_eq ha, if_neg (not_le_of_gt h),
      abs_of_nonneg (by positivity), mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hγ.le)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hm)]

set_option maxHeartbeats 850000 in
theorem compactTorusSectorWilsonConnector_bounds (P : ℕ) {ρ γ δ c a : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 ≤ δ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (ha : 0 < a)
    (hsmall : 2*δ*(Real.exp (2*γ/a))^2 ≤ c/2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (L : ℝ) [Fact (0 < L)] {s : ℝ} (u m : ℂ),
      1 ≤ L → 0 < s → ‖u‖ = 1 → c ≤ u.re → a ≤ (m*u).re →
      let r := wilsonSectorRadius ρ γ a s
      let θ := u * (s : ℂ) - (2*δ*r^2 : ℝ)
      let H := compactTorusSectorWilsonConnector L ρ γ δ a s u m
      0 < θ.re ∧
      (∀ z, ENNReal.ofReal (r^2) * ‖H z‖ₑ ≤ ENNReal.ofReal B) ∧
      (∀ η : PAMTorus L, ENNReal.ofReal (r⁻¹^2) *
        (∫⁻ ζ, compactTorusHeatWeight L r P (η-ζ) * ‖H (η-ζ)‖ₑ) ≤ ENNReal.ofReal B) := by
  let b := Real.exp (2*γ/a)
  let κ := c/4
  let a' := min a 1
  let ρ' := Real.sqrt a' * ρ
  have ha' : 0 < a' := lt_min ha zero_lt_one
  have ha'₁ : a' ≤ 1 := min_le_right _ _
  have hb : 1 ≤ b := Real.one_le_exp_iff.mpr (by positivity)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκ₂ : κ ≤ 2 := by dsimp [κ]; linarith
  have hHi : (1:ℝ) ≤ 2/κ := (le_div_iff₀ hκ).mpr (by simpa only [one_mul] using hκ₂)
  have hHi' : (1:ℝ) ≤ (2/κ)/a' := (le_div_iff₀ ha').mpr (by simpa only [one_mul] using ha'₁.trans hHi)
  have hρ'ρ : ρ' ≤ ρ := by
    dsimp [ρ']
    exact mul_le_of_le_one_left hρ.le (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ha'₁)
  obtain ⟨B₀,hB₀,hHead⟩ := compactTorusComplexConnector_uniform P (R := b*ρ) (Γ := γ⁻¹)
    (a := 1) hρ hρ₁ (inv_nonneg.mpr hγ.le) hκ zero_lt_one hHi
  obtain ⟨B₁,hB₁,hTail⟩ := compactTorusComplexConnector_uniform P (R := b*ρ) (Γ := γ⁻¹)
    (ρ := ρ') (a := 1) (by dsimp [ρ']; positivity) (hρ'ρ.trans hρ₁)
    (inv_nonneg.mpr hγ.le) hκ zero_lt_one hHi'
  refine ⟨max B₀ B₁,hB₀.trans (le_max_left _ _),?_⟩
  intro L hL s u m hL₁ hs hu hSector hm r θ H
  let C := u * ((wilsonSectorJacobian ρ γ a s : ℂ) * Complex.exp (-((m*u)*(s:ℂ))))
  obtain ⟨hAmp₀,hAmp₁⟩ := wilsonSectorAmplitude_bounds (ρ := ρ) hγ ha hs hu hm
  have hRadius :
      0 < r ∧ r^2 ≤ b^2*s ∧
      (s ≤ ρ^2 ∧ r^2 = s ∨ ρ^2 < s ∧ ρ ≤ r ∧ r ≤ b*ρ) := by
    by_cases h : s ≤ ρ^2
    · have hR : r = Real.sqrt s := wilsonSectorRadius_head ha hs.le h
      have hR₂ : r^2 = s := by rw [hR, Real.sq_sqrt hs.le]
      refine ⟨hR ▸ Real.sqrt_pos.mpr hs,?_,Or.inl ⟨h,hR₂⟩⟩
      rw [hR₂]
      simpa only [one_pow,one_mul] using
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hb 2) hs.le
    · obtain ⟨hLo,hHi⟩ := wilsonSectorRadius_tail_bounds hρ hγ.le ha (lt_of_not_ge h)
      have hr : 0 < r := hρ.trans_le hLo
      refine ⟨hr,?_,Or.inr ⟨lt_of_not_ge h,hLo,hHi⟩⟩
      calc
        _ ≤ (b*ρ)^2 := pow_le_pow_left₀ hr.le hHi 2
        _ = b^2*ρ^2 := mul_pow b ρ 2
        _ ≤ b^2*s := mul_le_mul_of_nonneg_left (le_of_not_ge h) (sq_nonneg _)
  obtain ⟨hθ,hRe,hTop,hSec⟩ := angledHeat_shortTime_sector hu hc hSector hs hδ hRadius.2.1 hsmall
  have hθ₀ : θ ≠ 0 := fun h ↦ hθ.ne' (congrArg Complex.re h)
  have hTimeLo : 1*s ≤ ‖θ‖ / κ := by
    rw [one_mul,le_div_iff₀ hκ,mul_comm]
    exact (mul_le_mul_of_nonneg_right (by dsimp [κ]; linarith) hs.le).trans (hRe.trans (Complex.re_le_norm θ))
  have hTimeHi : ‖θ‖ / κ ≤ (2/κ)*s :=
    (div_le_div_of_nonneg_right hTop hκ.le).trans_eq (by ring)
  have hNorm (B : ℝ) (hB : B ≤ max B₀ B₁) :
      ((∀ z, ENNReal.ofReal (r^2) * ‖C * compactTorusComplexHeat4 L θ z‖ₑ ≤ ENNReal.ofReal B) ∧
      (∀ η : PAMTorus L, ENNReal.ofReal (r⁻¹^2) *
        (∫⁻ ζ, compactTorusHeatWeight L r P (η-ζ) *
          ‖C * compactTorusComplexHeat4 L θ (η-ζ)‖ₑ) ≤ ENNReal.ofReal B)) →
      (∀ z, ENNReal.ofReal (r^2) * ‖H z‖ₑ ≤ ENNReal.ofReal (max B₀ B₁)) ∧
      (∀ η : PAMTorus L, ENNReal.ofReal (r⁻¹^2) *
        (∫⁻ ζ, compactTorusHeatWeight L r P (η-ζ) * ‖H (η-ζ)‖ₑ) ≤
        ENNReal.ofReal (max B₀ B₁)) := by
    intro ⟨hSup,hMass⟩
    exact ⟨fun z ↦ (hSup z).trans (ENNReal.ofReal_le_ofReal hB),
      fun z ↦ (hMass z).trans (ENNReal.ofReal_le_ofReal hB)⟩
  refine ⟨hθ,?_⟩
  rcases hRadius.2.2 with ⟨h,hR⟩ | ⟨h,hLo,hHi⟩
  · exact hNorm B₀ (le_max_left _ _) (hHead L C hL₁ hRadius.1 hs hθ₀ hSec hTimeLo hTimeHi
      (.inl ⟨h,hR,hAmp₀ h⟩))
  · have hTimeLo' : 1*(a'*s) ≤ ‖θ‖/κ := by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right ha'₁ hs.le).trans hTimeLo
    have hTimeHi' : ‖θ‖/κ ≤ ((2/κ)/a')*(a'*s) := hTimeHi.trans_eq (by
      field_simp
      ring)
    have hs' : ρ'^2 ≤ a'*s := by
      dsimp [ρ']
      rw [mul_pow,Real.sq_sqrt ha'.le]
      exact mul_le_mul_of_nonneg_left h.le ha'.le
    have hTailAmp : ‖C‖ ≤ γ⁻¹ * Real.exp (-(a'*s)/2) := (hAmp₁ h).trans <|
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have hScale := mul_le_mul_of_nonneg_right (min_le_left a 1) hs.le
        change a'*s ≤ a*s at hScale
        linarith [neg_mul a s])) (inv_nonneg.mpr hγ.le)
    exact hNorm B₁ (le_max_right _ _) (hTail L C hL₁ hRadius.1 (mul_pos ha' hs) hθ₀ hSec hTimeLo' hTimeHi'
      (.inr ⟨hs',hρ'ρ.trans hLo,hHi,hTailAmp⟩))

theorem compactTorusSectorWilsonConnector_smoothing (L : ℝ) [Fact (0 < L)]
    {ρ γ δ a s : ℝ} (hs : 0 < s) {u m : ℂ} (hδ : 0 < δ) (x y : PAMTorus L) :
    let r := wilsonSectorRadius ρ γ a s
    let θ := u * (s : ℂ) - (2 * δ * r^2 : ℝ)
    0 < r → 0 < θ.re →
    (∫ z : PAMTorus L × PAMTorus L,
      (compactTorusHeat4 L (δ*r^2) (x-z.1) : ℂ) *
        (compactTorusHeat4 L (δ*r^2) (y-z.2) : ℂ) *
        compactTorusSectorWilsonConnector L ρ γ δ a s u m (z.1-z.2) ∂(volume.prod volume)) =
      wilsonSectorJacobian ρ γ a s • angledHeatPathIntegrand4 L u m s (x-y) := by
  intro r θ hr hθ
  let c := u * ((wilsonSectorJacobian ρ γ a s : ℂ) * Complex.exp (-((m*u)*(s:ℂ))))
  have hForward := compactComplexConnector_pair_smoothing L
    (show 0 < δ*r^2 by positivity) hθ c x y
  have hTimeEq : θ + 2 * ((δ*r^2 : ℝ) : ℂ) = u*(s:ℂ) := by
    dsimp only [θ]
    push_cast
    ring
  rw [hTimeEq] at hForward
  refine hForward.trans ?_
  simp only [c,angledHeatPathIntegrand4,angledTorusHeat4,if_pos hs,Complex.real_smul]
  ring

theorem compactTorusSlitSectorWilsonConnector_bounds (P : ℕ) {ρ γ δ a ϑ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 ≤ δ)
    (ha : 0 < a) (hϑ : 0 < ϑ) (hϑ₂ : ϑ ≤ 2)
    (hSmall : 2*δ*(Real.exp (2*γ/(a*(ϑ/2))))^2 ≤ (ϑ/2)/2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (L : ℝ) [Fact (0 < L)] {s : ℝ} (m : ℂ),
      1 ≤ L → 0 < s → a ≤ ‖m‖ →
      ϑ * ‖m‖ ≤ Metric.infDist m {z : ℂ | z.re ≤ 0 ∧ z.im = 0} →
      let a₀ := a*(ϑ/2)
      let r := wilsonSectorRadius ρ γ a₀ s
      let θ := principalHeatAngle m * (s : ℂ) - (2*δ*r^2 : ℝ)
      let H := compactTorusSectorWilsonConnector L ρ γ δ a₀ s (principalHeatAngle m) m
      0 < θ.re ∧
      (∀ z, ENNReal.ofReal (r^2) * ‖H z‖ₑ ≤ ENNReal.ofReal B) ∧
      (∀ η : PAMTorus L, ENNReal.ofReal (r⁻¹^2) *
        (∫⁻ ζ, compactTorusHeatWeight L r P (η-ζ) * ‖H (η-ζ)‖ₑ) ≤ ENNReal.ofReal B) := by
  obtain ⟨B,hB,h⟩ := compactTorusSectorWilsonConnector_bounds P hρ hρ₁ hγ hδ
    (show 0 < ϑ/2 by positivity) (show ϑ/2 ≤ 1 by linarith) (show 0 < a*(ϑ/2) by positivity) hSmall
  refine ⟨B,hB,?_⟩
  intro L hL s m hL₁ hs hm hSlit
  obtain ⟨hRay,hMass⟩ := principalHeatAngle_slit_sector m ha hm hϑ hSlit
  exact h L (principalHeatAngle m) m hL₁ hs (principalHeatAngle_norm _) hRay hMass

end PAM4D
