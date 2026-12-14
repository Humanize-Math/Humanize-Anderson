import PAM4D.TaggedProjectedIntegrability
import PAM4D.WilsonRetainedDegreeSplit
import PAM4D.WilsonLocalMeanDecomposition

/-!
# The physical diagonal subtraction in each `(2,2)` source
-/

open Function MeasureTheory Finset
open scoped BigOperators Classical ContinuousMap ENNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

def taggedWilsonCovarianceDiagonal4 {I : Type} (e : Fin 4 ≃ I) (τ : ℝ) (b : ℂ) (z : I → T) : ℂ :=
  wilsonRelativeLift (fun w : Fin 3 → T => b * (compactDiagonalProfile4 L τ w : ℂ)) (z ∘ e)

theorem taggedWilsonCovarianceDiagonal4_continuous {I : Type} (e : Fin 4 ≃ I) {τ : ℝ} (hτ : 0 < τ) (b : ℂ) :
    Continuous (taggedWilsonCovarianceDiagonal4 (L := L) e τ b) :=
  (wilsonRelativeLift_continuous (continuous_const.mul (Complex.continuous_ofReal.comp
    (wilsonCompactDiagonalProfile4_continuous hτ)))).comp (continuous_pi fun j => continuous_apply (e j))

theorem taggedWilsonCovarianceDiagonal4_stationary {I : Type} (e : Fin 4 ≃ I) (τ : ℝ) (b : ℂ) (a : T) (z : I → T) :
    taggedWilsonCovarianceDiagonal4 e τ b (fun j => a+z j) = taggedWilsonCovarianceDiagonal4 e τ b z := by
  unfold taggedWilsonCovarianceDiagonal4 wilsonRelativeLift
  simp only [Function.comp_apply,add_sub_add_left_eq_sub]

theorem taggedWilsonCovarianceDiagonal4_heat_product {I : Type} [Fintype I] (e : Fin 4 ≃ I) (τ : ℝ)
    (b : ℂ) (z : I → T) :
    taggedWilsonCovarianceDiagonal4 e τ b z = b * ∫ a : T, ∏ j : I, (compactTorusHeat4 L τ (z j-a) : ℂ) := by
  have hD := taggedDiagonalDaughter4_eq_heat_integral (L := L) τ (fun j => z (e j.succ)) (z (e 0))
  unfold taggedWilsonCovarianceDiagonal4 wilsonRelativeLift
  simp only [Function.comp_apply]
  change b * taggedDiagonalDaughter4 τ (fun j => z (e j.succ)) (z (e 0)) = _
  rw [hD]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun a => ?_
  unfold taggedSlotHeatFactors4
  dsimp only
  rw [← e.prod_comp (fun j => (compactTorusHeat4 L τ (z j-a) : ℂ))]
  exact (Fin.prod_univ_succ (fun j : Fin 4 => (compactTorusHeat4 L τ (z (e j)-a) : ℂ))).symm

theorem taggedWilsonCovarianceDiagonal4_order_independent {I : Type} [Fintype I] (e e' : Fin 4 ≃ I)
    (τ : ℝ) (b : ℂ) : taggedWilsonCovarianceDiagonal4 (L := L) e τ b = taggedWilsonCovarianceDiagonal4 e' τ b := by
  funext z
  rw [taggedWilsonCovarianceDiagonal4_heat_product,taggedWilsonCovarianceDiagonal4_heat_product]

/-- Put the covariance diagonal at the actual binary connector port.
Only the ordering of its three other endpoints remains to be chosen. -/
theorem taggedWilsonCovarianceDiagonal4_at_port {I : Type} [Fintype I]
    (e : Fin 4 ≃ Option I) (ord : Fin 3 ≃ I) (τ : ℝ) (b : ℂ) (z : I → T) (η : T) :
    taggedWilsonCovarianceDiagonal4 e τ b (unoptionEndpoints (z,η)) =
      b * taggedDiagonalDaughter4 τ (z ∘ ord) η := by
  let e' := (finSuccEquiv 3).trans (Equiv.optionCongr ord)
  rw [taggedWilsonCovarianceDiagonal4_order_independent e e' τ b]
  unfold taggedWilsonCovarianceDiagonal4 wilsonRelativeLift taggedDiagonalDaughter4
  rfl

theorem taggedWilsonCovarianceDiagonal4_sub_projected {I : Type} [Fintype I] (e : Fin 4 ≃ I)
    {r τ : ℝ} (hτ : 0 < τ) (p : ℕ) (F : (I → T) → ℂ)
    (hF : Continuous F) (hS : ∀ a z, F (fun j => a+z j) = F z) :
    let b := ∫ z, wilsonEndpointRelativeProfile e F z
    endpointAnchoredNorm r p (fun z => F z-taggedWilsonCovarianceDiagonal4 e τ b z) =
      wilsonProjectedEndpointNorm e r p τ F := by
  intro b
  let R (z : I → T) := F z-taggedWilsonCovarianceDiagonal4 e τ b z
  have hRC : Continuous R := hF.sub (taggedWilsonCovarianceDiagonal4_continuous e hτ b)
  have hRS (a : T) (z : I → T) : R (fun j => a+z j) = R z := by
    unfold R
    rw [hS,taggedWilsonCovarianceDiagonal4_stationary]
  rw [← endpointAnchoredNorm_reindex 0 e r p R hRC.measurable hRS]
  have hReindex : (fun z : Fin 4 → T => R (z ∘ e.symm)) =
      wilsonRelativeLift (wilsonRelativeZeroMass τ (wilsonEndpointRelativeProfile e F)) := by
    funext z
    have he : (z ∘ e.symm) ∘ e = z := by funext j; simp
    unfold R taggedWilsonCovarianceDiagonal4
    rw [he]
    have hLift := congrFun (wilsonEndpointRelativeProfile_lift_eq e hS) z
    unfold wilsonRelativeZeroMass wilsonRelativeLift at *
    rw [← hLift]
    rfl
  rw [hReindex, wilsonProjectedEndpointNorm]

set_option maxHeartbeats 650000 in
theorem taggedWilsonCovarianceDiagonal4_norm (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Type} [Fintype I] {L r : ℝ} [Fact (0 < L)], 0 < r →
      ∀ (e : Fin 4 ≃ I) (b : ℂ), endpointAnchoredNorm r p
        (taggedWilsonCovarianceDiagonal4 (L := L) e (δ*r^2) b) ≤ ENNReal.ofReal (C * ‖b‖) := by
  obtain ⟨C,hC,hB⟩ := taggedCovarianceDiagonalDensity4_weighted p hδ
  refine ⟨C,hC,?_⟩
  intro I hI L r hL hr e b
  have hτ : 0 < δ*r^2 := mul_pos hδ (sq_pos_of_pos hr)
  let F := taggedWilsonCovarianceDiagonal4 (L := L) e (δ*r^2) b
  let g := taggedCovarianceDiagonalDensity4 (L := L) δ r b
  have hF : Continuous F := taggedWilsonCovarianceDiagonal4_continuous e hτ b
  have hS : ∀ a z, F (fun j => a+z j) = F z := taggedWilsonCovarianceDiagonal4_stationary e _ b
  have hg : Continuous g := continuous_const.mul (Complex.continuous_ofReal.comp (wilsonCompactDiagonalProfile4_continuous hτ))
  have hEq : (fun z : Fin 4 → PAMTorus L => F (z ∘ e.symm)) = wilsonRelativeLift g := by
    funext z
    have he : (z ∘ e.symm) ∘ e = z := by funext j; simp
    unfold F taggedWilsonCovarianceDiagonal4
    rw [he]
    rfl
  change endpointAnchoredNorm r p F ≤ _
  rw [← endpointAnchoredNorm_reindex 0 e r p F hF.measurable hS, hEq, endpointAnchoredNorm_relativeLift hr p hg.measurable hg]
  have hW (z : Fin 3 → PAMTorus L) : 0 ≤ uvScaledExteriorWeight r p z :=
    zero_le_one.trans (uvScaledExteriorWeight_one_le hr p z)
  let w (z : Fin 3 → PAMTorus L) := uvScaledExteriorWeight r p z * ‖g z‖
  have hW₀ (z : Fin 3 → PAMTorus L) : 0 ≤ w z := mul_nonneg (hW _) (norm_nonneg _)
  have hwC : Continuous w := (uvScaledExteriorWeight_continuous r p L).mul hg.norm
  unfold uvWeightedL1
  change ENNReal.ofReal (∫ z, w z) ≤ _
  rw [ofReal_integral_eq_lintegral_ofReal
    (hwC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (.of_forall hW₀)]
  have he (z : Fin 3 → PAMTorus L) : ENNReal.ofReal (w z) = ENNReal.ofReal (uvScaledExteriorWeight r p z) * ‖g z‖ₑ := by
    simp only [w, ENNReal.ofReal_mul (hW z), ofReal_norm_eq_enorm]
  simp_rw [he]
  exact hB hr b

theorem taggedThirdBinary22_endpoint_sub {I J : Type} (F F₀ : (Option I → T) → ℂ) (G G₀ : (Option J → T) → ℂ)
    (H : T → ℂ) (hF : Continuous F) (hF₀ : Continuous F₀) (hG : Continuous G) (hG₀ : Continuous G₀)
    (hH : Continuous H) :
    (fun z => endpointBinarySource F G H z-endpointBinarySource F₀ G₀ H z) =
      fun z => endpointBinarySource F (G-G₀) H z + endpointBinarySource (F-F₀) G₀ H z := by
  funext z
  let f (p : T×T) := F (unoptionEndpoints (z ∘ Sum.inl,p.1))
  let f₀ (p : T×T) := F₀ (unoptionEndpoints (z ∘ Sum.inl,p.1))
  let g (p : T×T) := G (unoptionEndpoints (z ∘ Sum.inr,p.2))
  let g₀ (p : T×T) := G₀ (unoptionEndpoints (z ∘ Sum.inr,p.2))
  let h (p : T×T) := H (p.1-p.2)
  let ν := (volume : Measure T).prod (volume : Measure T)
  have fC : Continuous f := hF.comp (continuous_unoptionEndpoints.comp (continuous_const.prodMk continuous_fst))
  have f₀C : Continuous f₀ := hF₀.comp (continuous_unoptionEndpoints.comp (continuous_const.prodMk continuous_fst))
  have gC : Continuous g := hG.comp (continuous_unoptionEndpoints.comp (continuous_const.prodMk continuous_snd))
  have g₀C : Continuous g₀ := hG₀.comp (continuous_unoptionEndpoints.comp (continuous_const.prodMk continuous_snd))
  have hC : Continuous h := hH.comp (continuous_fst.sub continuous_snd)
  have hI {q : T×T → ℂ} (hq : Continuous q) : Integrable q ν := hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ p, f p*h p*g p ∂ν)-(∫ p, f₀ p*h p*g₀ p ∂ν) =
    (∫ p, f p*h p*(g p-g₀ p) ∂ν)+(∫ p, (f p-f₀ p)*h p*g₀ p ∂ν)
  rw [← integral_sub (hI ((fC.mul hC).mul gC)) (hI ((f₀C.mul hC).mul g₀C)),
    ← integral_add (hI ((fC.mul hC).mul (gC.sub g₀C))) (hI (((fC.sub f₀C).mul hC).mul g₀C))]
  exact integral_congr_ae (.of_forall fun p => by simp only [Pi.sub_apply,Pi.add_apply]; ring)

set_option maxHeartbeats 850000 in
theorem taggedThirdBinary22_endpoint_correction_norm {I J : Type} [Fintype I] [Fintype J] (i : I)
    {r : ℝ} (hr : 0 < r) (p : ℕ) (H : T → ℂ) (hH : Continuous H)
    (F F₀ : (Option I → T) → ℂ) (G G₀ : (Option J → T) → ℂ)
    (hF : Continuous F) (hF₀ : Continuous F₀) (hG : Continuous G) (hG₀ : Continuous G₀)
    (hSF : ∀ a z, F (fun j => a+z j) = F z) (hSF₀ : ∀ a z, F₀ (fun j => a+z j) = F₀ z)
    (hSG : ∀ a z, G (fun j => a+z j) = G z) (hSG₀ : ∀ a z, G₀ (fun j => a+z j) = G₀ z)
    (C : ℝ≥0∞) (hC : ENNReal.ofReal (r⁻¹^2) * (∫⁻ d : T, compactTorusHeatWeight L r p d * ‖H d‖ₑ) ≤ C) :
    aritySpatialScale r 3 * endpointAnchoredNorm r p (fun z => endpointBinarySource F G H z-endpointBinarySource F₀ G₀ H z) ≤
      C * (endpointAnchoredNorm r p F * endpointAnchoredNorm r p (G-G₀) +
        endpointAnchoredNorm r p (F-F₀) * endpointAnchoredNorm r p G₀) := by
  have hSR (a : T) (z : Option I → T) : (F-F₀) (fun j => a+z j) = (F-F₀) z := by simp only [Pi.sub_apply,hSF,hSF₀]
  have hSS (a : T) (z : Option J → T) : (G-G₀) (fun j => a+z j) = (G-G₀) z := by simp only [Pi.sub_apply,hSG,hSG₀]
  have hBin (F₁ : (Option I → T) → ℂ) (G₁ : (Option J → T) → ℂ) (hF₁ : Continuous F₁) (hG₁ : Continuous G₁)
      (hFS : ∀ a z, F₁ (fun j => a+z j) = F₁ z) (hGS : ∀ a z, G₁ (fun j => a+z j) = G₁ z) :
      aritySpatialScale r 3 * endpointAnchoredNorm r p (endpointBinarySource F₁ G₁ H) ≤
        C * endpointAnchoredNorm r p F₁ * endpointAnchoredNorm r p G₁ := by
    have hI (x : I → T) (y : J → T) :
        Integrable (fun q : T×T => F₁ (unoptionEndpoints (x,q.1)) * H (q.1-q.2) * G₁ (unoptionEndpoints (y,q.2)))
          ((volume : Measure T).prod volume) := by
      have hF₂ := hF₁.comp (continuous_unoptionEndpoints.comp (continuous_const.prodMk continuous_fst) :
        Continuous (fun q : T×T => unoptionEndpoints (x,q.1)))
      have hG₂ := hG₁.comp (continuous_unoptionEndpoints.comp (continuous_const.prodMk continuous_snd) :
        Continuous (fun q : T×T => unoptionEndpoints (y,q.2)))
      exact ((hF₂.mul (hH.comp (continuous_fst.sub continuous_snd))).mul hG₂).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simpa only [wilsonMeanProjection_cov_radius,one_mul] using endpointAnchoredNorm_binary_normalized i hr p
      (k := 3) (a := 2) (b := 2) (by decide) F₁ G₁ H hF₁.measurable hG₁.measurable hH.measurable hFS hGS hI C hC
  rw [taggedThirdBinary22_endpoint_sub F F₀ G G₀ H hF hF₀ hG hG₀ hH, mul_add]
  refine (mul_le_mul_left' (endpointAnchoredNorm_add_le r p
    (endpointBinarySource_measurable F (G-G₀) H hF.measurable (hG.sub hG₀).measurable hH.measurable)) _).trans ?_
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  exact add_le_add (hBin F (G-G₀) hF (hG.sub hG₀) hSF hSS) (hBin (F-F₀) G₀ (hF.sub hF₀) hG₀ hSR hSG₀)

set_option maxHeartbeats 850000 in
theorem taggedThirdBinary22_real_correction_norm (p : ℕ) {ρ γ δ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ)
    (hSmall : 2*δ*(Real.exp (2*γ))^2 ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L r h t A : ℝ} [Fact (0 < L)], 1 ≤ L → 0 < r → r ≤ ρ → 0 ≤ h → 0 ≤ A →
      ∀ {I J : Type} [Fintype I] [Fintype J] (_i : I) (m : ℂ), 1 ≤ m.re →
      ∀ (F F₀ : (Option I → PAMTorus L) → ℂ) (G G₀ : (Option J → PAMTorus L) → ℂ),
      Continuous F → Continuous F₀ → Continuous G → Continuous G₀ →
      (∀ a z, F (fun j => a+z j) = F z) → (∀ a z, F₀ (fun j => a+z j) = F₀ z) →
      (∀ a z, G (fun j => a+z j) = G z) → (∀ a z, G₀ (fun j => a+z j) = G₀ z) →
      endpointAnchoredNorm r p F ≤ ENNReal.ofReal (A*h) → endpointAnchoredNorm r p G₀ ≤ ENNReal.ofReal (A*h) →
      endpointAnchoredNorm r p (F-F₀) ≤ ENNReal.ofReal (A*(h*Real.exp (-2*t)+h^2)) →
      endpointAnchoredNorm r p (G-G₀) ≤ ENNReal.ofReal (A*(h*Real.exp (-2*t)+h^2)) →
      let H := taggedMixed22Head4 δ r m
      aritySpatialScale r 3 * endpointAnchoredNorm r p (fun z => endpointBinarySource F G H z-endpointBinarySource F₀ G₀ H z) ≤
        ENNReal.ofReal (C*A^2*(h^2*Real.exp (-2*t)+h^3)) := by
  obtain ⟨C,hC,hConn⟩ := compactTorusAngledWilsonConnector_bounds p hρ hρ₁ hγ hδ.le zero_lt_one le_rfl hSmall
  refine ⟨2*C,by positivity,?_⟩
  intro L r h t A hL₀ hL hr hrρ hh hA I J hI hJ i m hm F F₀ G G₀ fC f₀C gC g₀C fS f₀S gS g₀S hF hG₀ hF₁ hG₁ H
  have hr₂ : r^2 ≤ ρ^2 := pow_le_pow_left₀ hr.le hrρ 2
  have hrEq : wilsonRadius ρ γ (r^2) = r := by rw [wilsonRadius, if_pos hr₂, Real.sqrt_sq hr.le]
  have he (d : PAMTorus L) : compactTorusAngledWilsonConnector L ρ γ δ (r^2) 1 m d = H d := by
    simpa only [Real.sqrt_sq hr.le,H] using compactTorusAngledWilsonConnector_real_short (γ := γ) (δ := δ)
      (sq_pos_of_pos hr) hr₂ m d
  have hθ : δ < 1 / 2 := by
    have he : 1 ≤ (Real.exp (2*γ))^2 := one_le_pow₀ (Real.one_le_exp (by positivity))
    have h := (mul_le_mul_of_nonneg_left he (show 0 ≤ 2*δ by positivity)).trans hSmall
    linarith
  have hHC : Continuous H := continuous_const.mul (Complex.continuous_ofReal.comp
    (uvCompactTorusHeat4_continuous (mul_pos (by linarith) (sq_pos_of_pos hr))))
  letI : (volume : Measure (PAMTorus L)).IsNegInvariant := ⟨by
    rw [volume_pi]
    exact (measurePreserving_pi (fun _ : Fin 4 => (volume : Measure (AddCircle L)))
      (fun _ : Fin 4 => (volume : Measure (AddCircle L)))
      (fun _ => Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq⟩
  have hRow := (hConn L (1:ℂ) m hL (sq_pos_of_pos hr) (by simp) (by simp) (by simpa using hm)).2.2 (0 : PAMTorus L)
  have hRow' : ENNReal.ofReal (r⁻¹^2) * (∫⁻ d : PAMTorus L, compactTorusHeatWeight L r p d * ‖H d‖ₑ) ≤ ENNReal.ofReal C := by
    rw [← lintegral_neg_eq_self (fun d : PAMTorus L => compactTorusHeatWeight L r p d * ‖H d‖ₑ)]
    simpa only [hrEq,zero_sub,he] using hRow
  refine (taggedThirdBinary22_endpoint_correction_norm i hr p H hHC F F₀ G G₀ fC f₀C gC g₀C
    fS f₀S gS g₀S _ hRow').trans ?_
  refine (mul_le_mul_left' (add_le_add (mul_le_mul' hF hG₁) (mul_le_mul' hF₁ hG₀)) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ A*h), ← ENNReal.ofReal_mul (by positivity : 0 ≤ A*(h*Real.exp (-2*t)+h^2)),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hC]
  congr 1
  ring

set_option maxHeartbeats 850000 in
/-- The retained antidiagonal insertion allocations of a `(2,2)`
correction are bounded by products of retained daughter norms. The
same cutoff `M` is used on the parent and each daughter. -/
theorem taggedThirdBinary22_retained_correction_norm {V : Type} [Fintype V] {I J : Type} [Fintype I] [Fintype J]
    (M p : ℕ) {r : ℝ} (hr : 0 < r) (v : V) (B : Finset V) (i : I) (H : T → ℂ) (hH : Continuous H)
    (F F₀ : (↥(insert v B) → Fin (M+1)) → (Option I → T) → ℂ)
    (G G₀ : (↥(insert v (hierarchyRemaining v \ B)) → Fin (M+1)) → (Option J → T) → ℂ)
    (hF : ∀ a, Continuous (F a)) (hF₀ : ∀ a, Continuous (F₀ a)) (hG : ∀ b, Continuous (G b)) (hG₀ : ∀ b, Continuous (G₀ b))
    (hSF : ∀ a x z, F a (fun j => x+z j) = F a z) (hSF₀ : ∀ a x z, F₀ a (fun j => x+z j) = F₀ a z)
    (hSG : ∀ b x z, G b (fun j => x+z j) = G b z) (hSG₀ : ∀ b x z, G₀ b (fun j => x+z j) = G₀ b z)
    (C : ℝ≥0∞) (hC : ENNReal.ofReal (r⁻¹^2) * (∫⁻ d : T, compactTorusHeatWeight L r p d * ‖H d‖ₑ) ≤ C) :
    let a (w : TaggedBinaryDegreeIndex M v) := (taggedBinaryDegreePair M v B w).1
    let b (w : TaggedBinaryDegreeIndex M v) := (taggedBinaryDegreePair M v B w).2
    let R₁ (x : ↥(insert v B) → Fin (M+1)) := F x-F₀ x
    let R₂ (x : ↥(insert v (hierarchyRemaining v \ B)) → Fin (M+1)) := G x-G₀ x
    let N (E : Type) [Fintype E] {Q : Type} (S : Finset Q) (D : Q → (E → T) → ℂ) :=
      ∑ n ∈ S, endpointAnchoredNorm r p (D n)
    let S₁ := wilsonRetainedSlotDegrees (↥(insert v B)) M
    let S₂ := wilsonRetainedSlotDegrees (↥(insert v (hierarchyRemaining v \ B))) M
    (∑ w ∈ wilsonRetainedSplitDegrees M v, aritySpatialScale r 3 * endpointAnchoredNorm r p (fun z =>
      endpointBinarySource (F (a w)) (G (b w)) H z-endpointBinarySource (F₀ (a w)) (G₀ (b w)) H z)) ≤
      C * (N (Option I) S₁ F * N (Option J) S₂ R₂ + N (Option I) S₁ R₁ * N (Option J) S₂ G₀) := by
  intro a b R₁ R₂ N S₁ S₂
  let d₁ (w : TaggedBinaryDegreeIndex M v) := endpointAnchoredNorm r p (F (a w)) * endpointAnchoredNorm r p (R₂ (b w))
  let d₂ (w : TaggedBinaryDegreeIndex M v) := endpointAnchoredNorm r p (R₁ (a w)) * endpointAnchoredNorm r p (G₀ (b w))
  refine (Finset.sum_le_sum (g := fun w => C*(d₁ w+d₂ w)) fun w _ => ?_).trans ?_
  · exact taggedThirdBinary22_endpoint_correction_norm i hr p H hH (F (a w)) (F₀ (a w)) (G (b w)) (G₀ (b w))
      (hF _) (hF₀ _) (hG _) (hG₀ _) (hSF _) (hSF₀ _) (hSG _) (hSG₀ _) C hC
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  exact mul_le_mul_left' (add_le_add
    (wilsonBinaryDegree_sum_le M v B (fun x => endpointAnchoredNorm r p (F x)) (fun x => endpointAnchoredNorm r p (R₂ x)))
    (wilsonBinaryDegree_sum_le M v B (fun x => endpointAnchoredNorm r p (R₁ x)) (fun x => endpointAnchoredNorm r p (G₀ x)))) C

end PAM4D
