import PAM4D.TaggedThirdSignedSource

/-! Weighted actual third source after subtracting the six massive diagonal contractions. -/

open Function MeasureTheory Finset
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
local instance taggedPhysicalSourceFin3DecEq : DecidableEq (Fin 3) := Classical.decEq _

set_option maxHeartbeats 2500000 in
theorem taggedThirdSignedEndpointSource4_actual_le (p : ℕ) {ρ γ δ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ)
    (hSmall : 2*δ*(Real.exp (2*γ))^2 ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω:ℂ))
      (m : Fin 3 → ℂ) (hm : ∀ i, 1 ≤ (m i).re) {G Q : Fin 3 → ℂ[X]}
      (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
      (M : ℕ) {ε t : ℝ} (hε : 0 < ε) (ht : t < wilsonShortEnd ε ρ),
      let r := wilsonLogRadius ε t
      let X := wilsonLogSampleVertex (u := 1) (by simp) (by simp) m G Q M (ρ := ρ) (γ := γ) hε hδ A t
      let H i := taggedMixed22Head4 δ r (m i)
      let Y := wilsonLogArityCap (P := P) p (u := 1) (by simp) (by simp) m G Q M (ρ := ρ) (γ := γ) hε hδ A
      let Z := wilsonLogProjectedCap (P := P) p (u := 1) (by simp) (by simp) m G Q M
        (ρ := ρ) (γ := γ) hε hδ A (k:=2) (by decide)
      (∑ n ∈ wilsonRetainedSlotDegrees (Fin 3) M, aritySpatialScale r 3 * endpointAnchoredNorm r p
        (taggedThirdSignedEndpointSource4 (P := P) X M δ r H n)) ≤
      ENNReal.ofReal C * (Y 4 t + 2*(Y 1 t*Y 3 t)+ Y 2 t*Z t) := by
  obtain ⟨C₀,hC₀,hHigh⟩ := taggedThird_highSourceNorm_actual_le (P := P) p hρ hρ₁ hγ hδ hSmall
  obtain ⟨K,hK,hConnector⟩ := compactTorusAngledWilsonConnector_bounds p hρ hρ₁ hγ hδ.le zero_lt_one le_rfl hSmall
  have hδh : δ < 1 / 2 := by
    have hE : 1 ≤ Real.exp (2*γ)^2 := one_le_pow₀ (Real.one_le_exp_iff.mpr (by positivity))
    have h := mul_le_mul_of_nonneg_left hE (show 0 ≤ 2*δ by positivity)
    linarith only [h,hSmall]
  obtain ⟨C₁,hC₁,hMiddle⟩ := taggedThirdBinary22_Wilson_lognorm_le (P := P) (V := Fin 3) p hδ
  refine ⟨C₀+6*K*C₁,by positivity,?_⟩
  intro L hL₀ B hL W φ hφ hcφ hφM hB ξ hξ hVersion A hA m hm G Q hG hQ M ε t hε ht r X H Y Z
  let T := PAMTorus L
  let s := wilsonHeatTime ε ρ γ t
  let τ := δ*r^2
  have hr : 0 < r := wilsonLogRadius_pos hε t
  have hτ : 0 < τ := mul_pos hδ (sq_pos_of_pos hr)
  have hθ : 0 < (1-2*δ)*r^2 := mul_pos (by linarith) (sq_pos_of_pos hr)
  obtain ⟨hs,hShort⟩ := wilsonHeatTime_short_exact hε hρ (γ := γ) ht
  change s = r^2 at hs
  change s ≤ ρ^2 at hShort
  have hS : 0 < s := hs.symm ▸ sq_pos_of_pos hr
  have hRadius : wilsonRadius ρ γ s = r := by
    rw [wilsonRadius,if_pos hShort,hs,Real.sqrt_sq hr.le]
  have hH (i : Fin 3) : Continuous (H i) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (uvCompactTorusHeat4_continuous hθ))
  have hHE (i : Fin 3) : compactTorusAngledWilsonConnector L ρ γ δ s 1 (m i) = H i := by
    funext x
    rw [compactTorusAngledWilsonConnector_real_short hS hShort,hs,Real.sqrt_sq hr.le]
  have hHK (i : Fin 3) : ENNReal.ofReal (r⁻¹^2) *
      (∫⁻ d : T, compactTorusHeatWeight L r p d * ‖H i d‖ₑ) ≤ ENNReal.ofReal K := by
    letI : (volume : Measure T).IsNegInvariant := torusProductVolume_isNegInvariant
    have hBound := (hConnector L 1 (m i) hL hS (by simp) (by simp) (by simpa using hm i)).2.2 (0 : T)
    rw [hRadius,hHE] at hBound
    rw [lintegral_sub_left_eq_self (fun d => compactTorusHeatWeight L r p d * ‖H i d‖ₑ) 0] at hBound
    exact hBound
  have hReg {I E : Type} [Fintype I] (root : I) (d : I → Fin 3) (e : I×Bool → E) (n : I → ℕ) :
      let F (z : E → T) := wilsonSlotEndpointFamily (P := P) X d n (z ∘ e)
      Measurable F ∧ Continuous F ∧ ∀ a z, F (fun j => a+z j) = F z :=
    wilsonEndpointFamily_actual_regular root d e hL W hφ hcφ hφM hB ξ hξ hVersion A hA
      (u := 1) (by simp) (by simp) m hτ s hG hQ (fun _ => M) n
  have hFL (i : Fin 3) (A : Finset (Fin 3)) (n : Fin 3 → ℕ) (a : ℕ) :
      Continuous (wilsonLeftEndpointFamily (P := P) X i n a A) := by
    have h := (hReg none (wilsonBinarySlotLabel i) (wilsonLeftEndpointIndex A) (fun v => v.elim a fun j => n j.1)).2.1
    apply h.congr
    intro z
    unfold wilsonLeftEndpointFamily wilsonSlotEndpointFamily wilsonBinarySlotLabel
    apply congrArg (fun f => wilsonEndpointFamily (P := P) f (z ∘ wilsonLeftEndpointIndex A))
    funext j
    cases j <;> rfl
  have hFR (i : Fin 3) (A : Finset (Fin 3)) (n : Fin 3 → ℕ) (a : ℕ) :
      Continuous (wilsonRightEndpointFamily (P := P) X i n a A) := by
    have h := (hReg none (wilsonBinarySlotLabel i) (wilsonRightEndpointIndex A) (fun v => v.elim a fun j => n j.1)).2.1
    apply h.congr
    intro z
    unfold wilsonRightEndpointFamily wilsonSlotEndpointFamily wilsonBinarySlotLabel
    apply congrArg (fun f => wilsonEndpointFamily (P := P) f (z ∘ wilsonRightEndpointIndex A))
    funext j
    cases j <;> rfl
  have hFU (i : Fin 3) (n : Fin 3 → ℕ) (a b : ℕ) :
      Continuous (wilsonUpwardEndpointFamily (P := P) X i n a b) := by
    have h := (hReg none (wilsonUpwardSlotLabel i) (wilsonUpwardEndpointIndex i)
      (fun v => v.elim a (fun u => u.elim b fun j => n j.1))).2.1
    apply h.congr
    intro z
    unfold wilsonUpwardEndpointFamily wilsonSlotEndpointFamily wilsonUpwardSlotLabel
    apply congrArg (fun f => wilsonEndpointFamily (P := P) f (z ∘ wilsonUpwardEndpointIndex i))
    funext j
    rcases j with (_ | _ | j) <;> rfl
  have hHighM (n : Fin 3 → Fin (M+1)) :
      Measurable (taggedThirdHighEndpointSource4 (P := P) X H (fun v => (n v:ℕ))) := by
    unfold taggedThirdHighEndpointSource4
    apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro j _
    refine (endpointUpwardSource_measurable _ _ (hFU i _ j.1.1 j.1.2).measurable (hH i).measurable).add ?_
    apply Finset.measurable_sum
    intro J _
    by_cases h : J.1.card = 1
    · simpa only [if_pos h] using (measurable_const : Measurable (fun _ : Fin 3×Bool → T => (0:ℂ)))
    · simp only [if_neg h,wilsonCompleteBinaryTerm]
      exact (endpointBinarySource_measurable _ _ _ (hFL i J.1 _ j.1.1).measurable
        (hFR i (hierarchyRemaining i \ J.1) _ j.1.2).measurable (hH i).measurable).comp
        (measurable_pi_lambda _ fun s => measurable_pi_apply (wilsonBinaryExteriorIndex i J.1 (mem_powerset.mp J.2) s))
  have hMiddleM (i : Fin 3) (J : WilsonEndpointSplit i) (h₁ : J.1.card = 1) (w : TaggedBinaryDegreeIndex M i) :
      Measurable (taggedThirdWilsonBinaryCorrection4 (P := P) X M δ r H i J h₁
        (taggedThird_binary22_complement_card4 i J h₁) w) := by
    unfold taggedThirdWilsonBinaryCorrection4
    apply Measurable.sub
    · refine (endpointBinarySource_measurable _ _ _ ?_ ?_ (hH i).measurable).comp
        (measurable_pi_lambda _ fun s => measurable_pi_apply (wilsonBinaryExteriorIndex i J.1 (mem_powerset.mp J.2) s))
      · rw [taggedWilsonLeftDegreeProfile4_endpoint X i J.1 (wilsonBlock_not_root i J)]
        exact (hReg none (wilsonBinarySlotLabel i) (wilsonLeftEndpointIndex J.1) _).1
      · rw [taggedWilsonRightDegreeProfile4_endpoint X i (hierarchyRemaining i \ J.1) (wilsonComplement_not_root i J.1)]
        exact (hReg none (wilsonBinarySlotLabel i) (wilsonRightEndpointIndex (hierarchyRemaining i \ J.1)) _).1
    · exact (endpointBinarySource_measurable _ _ _ (taggedWilsonCovarianceDiagonal4_continuous _ hτ _).measurable
        (taggedWilsonCovarianceDiagonal4_continuous _ hτ _).measurable (hH i).measurable).comp
        (measurable_pi_lambda _ fun s => measurable_pi_apply (wilsonBinaryExteriorIndex i J.1 (mem_powerset.mp J.2) s))
  have hMidCap (i : Fin 3) (J : WilsonEndpointSplit i) (h₁ : J.1.card = 1) :
      (∑ w ∈ wilsonRetainedSplitDegrees M i, aritySpatialScale r 3 * endpointAnchoredNorm r p
        (taggedThirdWilsonBinaryCorrection4 (P := P) X M δ r H i J h₁
          (taggedThird_binary22_complement_card4 i J h₁) w)) ≤
      ENNReal.ofReal K * ENNReal.ofReal C₁ * (Y 2 t * Z t) := by
    exact hMiddle hL W hφ hcφ hφM hB ξ hξ hVersion A hA (u := 1) (by simp) (by simp) m hG hQ
      M (ρ := ρ) (γ := γ) hε t i J h₁ (taggedThird_binary22_complement_card4 i J h₁)
      (H i) (hH i) (ENNReal.ofReal K) (hHK i)
  have hHi := hHigh hL W hφ hcφ hφM hB ξ hξ hVersion A hA m hm hG hQ M hε ht
  have hX : X = fun (i : Fin 3) (j : ℕ) (a b : T) (ω : Ω) =>
      wilsonSmoothedVertexEndpoint (u := 1) (by simp) (by simp) (m i) (G i) (Q i) M j hτ (r^2) (A ω) a b := by
    funext i j a b ω
    exact congrArg (fun v => wilsonSmoothedVertexEndpoint (u := 1) (by simp) (by simp)
      (m i) (G i) (Q i) M j hτ v (A ω) a b) hs
  have hHi' : (∑ n ∈ wilsonRetainedSlotDegrees (Fin 3) M, aritySpatialScale r 3 * endpointAnchoredNorm r p
        (taggedThirdHighEndpointSource4 (P := P) X H (fun v => (n v:ℕ)))) ≤
      ENNReal.ofReal C₀ * (Y 4 t+2*(Y 1 t*Y 3 t)) := by
    rw [hX]
    exact hHi
  refine (taggedThirdSignedEndpointSource4_bound X M p δ r H _ _ hHighM hMiddleM hHi' hMidCap).trans ?_
  change _ ≤ ENNReal.ofReal (C₀+6*K*C₁) * (Y 4 t+2*(Y 1 t*Y 3 t)+Y 2 t*Z t)
  rw [ENNReal.ofReal_add hC₀ (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),
    show ENNReal.ofReal (6:ℝ) = 6 by norm_num]
  let U := Y 4 t+2*(Y 1 t*Y 3 t)
  let V := Y 2 t*Z t
  change ENNReal.ofReal C₀*U+6*(ENNReal.ofReal K*ENNReal.ofReal C₁*V) ≤
    (ENNReal.ofReal C₀+6*ENNReal.ofReal K*ENNReal.ofReal C₁)*(U+V)
  rw [show 6*(ENNReal.ofReal K*ENNReal.ofReal C₁*V) = (6*ENNReal.ofReal K*ENNReal.ofReal C₁)*V by ring]
  have hA : ENNReal.ofReal C₀*U ≤ (ENNReal.ofReal C₀+6*ENNReal.ofReal K*ENNReal.ofReal C₁)*U :=
    mul_le_mul_right' le_self_add _
  have hB : (6*ENNReal.ofReal K*ENNReal.ofReal C₁)*V ≤ (ENNReal.ofReal C₀+6*ENNReal.ofReal K*ENNReal.ofReal C₁)*V :=
    mul_le_mul_right' le_add_self _
  exact (add_le_add hA hB).trans_eq (by rw [← mul_add])

/-- On the real bootstrap caps the weighted signed third source is the
sum of one high-order term and one decaying transient. -/
theorem taggedThirdSignedEndpointSource4_coupling_bound {Y : ℕ → ℝ≥0∞} {Z S : ℝ≥0∞}
    {C A₁ A₂ A₃ A₄ D h t : ℝ} (hC : 0 ≤ C) (h₁ : 0 ≤ A₁) (h₂ : 0 ≤ A₂)
    (h₃ : 0 ≤ A₃) (h₄ : 0 ≤ A₄) (hD : 0 ≤ D) (hh : 0 ≤ h)
    (hY₁ : Y 1 ≤ ENNReal.ofReal (A₁*h)) (hY₂ : Y 2 ≤ ENNReal.ofReal (A₂*h))
    (hY₃ : Y 3 ≤ ENNReal.ofReal (A₃*h^2)) (hY₄ : Y 4 ≤ ENNReal.ofReal (A₄*h^3))
    (hZ : Z ≤ ENNReal.ofReal (D*(A₂*h*Real.exp (-2*t)+(A₃+2*A₁*A₂)*h^2)))
    (hS : S ≤ ENNReal.ofReal C*(Y 4+2*(Y 1*Y 3)+Y 2*Z)) :
    S ≤ ENNReal.ofReal
      (C*(A₄+2*A₁*A₃+A₂*D*(A₂+A₃+2*A₁*A₂))*h^2*(h+Real.exp (-2*t))) := by
  have hC₀ := taggedThird_highSourceNorm_coupling_bound hC h₁ h₃ h₄ hh hY₁ hY₃ hY₄
    (le_refl (ENNReal.ofReal C*(Y 4+2*(Y 1*Y 3))))
  have hM : ENNReal.ofReal C*(Y 2*Z) ≤
      ENNReal.ofReal (C*A₂*h*(D*(A₂*h*Real.exp (-2*t)+(A₃+2*A₁*A₂)*h^2))) := by
    have h := mul_le_mul_left' (mul_le_mul' hY₂ hZ) (ENNReal.ofReal C)
    rw [← ENNReal.ofReal_mul (mul_nonneg h₂ hh), ← ENNReal.ofReal_mul hC] at h
    simpa only [mul_assoc] using h
  refine hS.trans ?_
  rw [mul_add]
  refine (add_le_add hC₀ hM).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith only [
    mul_nonneg (show 0 ≤ C*(A₄+2*A₁*A₃+A₂*D*(A₃+2*A₁*A₂))*h^2 by positivity) (Real.exp_nonneg (-2*t)),
    (show 0 ≤ C*A₂^2*D*h^3 by positivity)]

end PAM4D
