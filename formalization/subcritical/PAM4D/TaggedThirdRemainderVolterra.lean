import PAM4D.TaggedThirdPrincipalDuhamel
import PAM4D.TaggedProfileError
import PAM4D.WilsonRetainedVolterra

/-!
# Transport of the difference between the physical and leading third profiles
-/

open Function MeasureTheory Finset Set
open scoped BigOperators Classical ENNReal Interval

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "Z" => (Fin 5 → PAMTorus L)
local notation "W" => (Fin 6 → PAMTorus L)

theorem wilsonExteriorHeatTransport_sub_continuous4 {I : Type} [Fintype I] {s : ℝ} (hs : 0 < s)
    (F G : (I → PAMTorus L) → ℂ) (hF : Continuous F) (hG : Continuous G) (z : I → PAMTorus L) :
    wilsonExteriorHeatTransport s (F-G) z = wilsonExteriorHeatTransport s F z-wilsonExteriorHeatTransport s G z := by
  let k := wilsonExteriorHeatKernel s z
  have hK : Continuous k := continuous_finset_prod _ (fun j _ => Complex.continuous_ofReal.comp
    ((uvCompactTorusHeat4_continuous hs).comp (continuous_const.sub (continuous_apply j))))
  have hk (f : (I → PAMTorus L) → ℂ) (hf : Continuous f) : Integrable (fun y => k y*f y) :=
    (hK.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold wilsonExteriorHeatTransport
  simp_rw [Pi.sub_apply,mul_sub]
  exact integral_sub (hk F hF) (hk G hG)

set_option maxHeartbeats 850000 in
/-- Subtracting the exact moving-radius formula for the six leading
attachments from the physical third cumulant transports the signed
source difference with the same heat kernel, once per source time. -/
theorem taggedThirdRemainder4_transport_sub {ε δ t : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ht : 0 < t)
    (F₀ G₀ : Z → ℂ) (F₁ G₁ : W → ℂ) (F G : ℝ → Z → ℂ)
    (hC₀ : Continuous F₀) (hD₀ : Continuous G₀)
    (hC : ∀ s ∈ Ioo 0 t, Continuous (F s)) (hD : ∀ s ∈ Ioo 0 t, Continuous (G s)) :
    let r := wilsonLogRadius ε
    let a (s : ℝ) := δ*(r t^2-r s^2)
    let Φ (s : ℝ) (f : Z → ℂ) := wilsonExteriorHeatTransport (a s) (wilsonRelativeLift f)
    (∀ z, IntegrableOn (fun s => Φ s (F s) z) (Ioo 0 t)) →
    (∀ z, IntegrableOn (fun s => Φ s (G s) z) (Ioo 0 t)) →
    (∀ z, F₁ z = Φ 0 F₀ z + ∫ s in Ioo 0 t, Φ s (F s) z) →
    (∀ z, G₁ z = Φ 0 G₀ z + ∫ s in Ioo 0 t, Φ s (G s) z) →
    ∀ z, F₁ z-G₁ z = Φ 0 (F₀-G₀) z + ∫ s in Ioo 0 t, Φ s (F s-G s) z := by
  intro r a Φ hFI hGI hF hG z
  have ha (s : ℝ) (hs : s < t) : 0 < a s := by
    apply mul_pos hδ (sub_pos.mpr _)
    exact pow_lt_pow_left₀ (wilsonLogRadius_strictMono hε hs) (wilsonLogRadius_pos hε s).le (by decide : 2 ≠ 0)
  have hΦ (s : ℝ) (hs : s < t) (f g : Z → ℂ) (hf : Continuous f) (hg : Continuous g) :
      Φ s (f-g) z = Φ s f z-Φ s g z :=
    wilsonExteriorHeatTransport_sub_continuous4 (ha s hs) _ _ (wilsonRelativeLift_continuous hf)
      (wilsonRelativeLift_continuous hg) z
  have hEq : (∫ s in Ioo 0 t, Φ s (F s-G s) z) = ∫ s in Ioo 0 t, Φ s (F s) z-Φ s (G s) z := by
    exact setIntegral_congr_fun measurableSet_Ioo (fun s hs => hΦ s hs.2 (F s) (G s) (hC s hs) (hD s hs))
  rw [hF z,hG z,hΦ 0 ht F₀ G₀ hC₀ hD₀,hEq, integral_sub (hFI z) (hGI z)]
  abel

set_option maxHeartbeats 850000 in
/-- The moving-radius third remainder norm uses the true high-arity
kernel once per elapsed source interval. The source norm in this result
is the norm of the signed density after diagonal subtraction. -/
theorem taggedThirdRemainder4_weighted_volterra {p : ℕ} (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L ε t : ℝ} [Fact (0 < L)], 0 < ε → 0 < t →
      ∀ (f₀ : (Fin 5 → PAMTorus L) → ℂ) (f : ℝ → (Fin 5 → PAMTorus L) → ℂ)
        (F₁ : (Fin 6 → PAMTorus L) → ℂ),
      Continuous f₀ → (∀ v ∈ Ioo 0 t, Continuous (f v)) →
      let r := wilsonLogRadius ε
      let T₀ := wilsonExteriorHeatTransport (δ*(r t^2-ε^2)) (wilsonRelativeLift f₀)
      let Y (v : ℝ) := wilsonExteriorHeatTransport (δ*(r t^2-r v^2)) (wilsonRelativeLift (f v))
      Measurable ((Ioo 0 t ×ˢ (Set.univ : Set (Fin 6 → PAMTorus L))).indicator (uncurry Y)) →
      (∀ z, F₁ z = T₀ z + ∫ v in Ioo 0 t, Y v z) →
      aritySpatialScale (r t) 3 * endpointAnchoredNorm (r t) p F₁ ≤
        ENNReal.ofReal (C * arityKernel p 3 t) * (aritySpatialScale ε 3 * endpointAnchoredNorm ε p (wilsonRelativeLift f₀)) +
        ∫⁻ v in Ioo 0 t, ENNReal.ofReal (C*arityKernel p 3 (t-v)) *
          (aritySpatialScale (r v) 3 * endpointAnchoredNorm (r v) p (wilsonRelativeLift (f v))) := by
  obtain ⟨C,hC,hV⟩ := wilsonChannel_duhamel hp hδ
  refine ⟨C,hC,?_⟩
  intro L ε t hL hε ht f₀ f F₁ hFC hC₁ r T₀ Y hYM hEq
  exact hV (k := 3) (by decide) hε ht f₀ f F₁ hFC.measurable hFC
    (fun h => (Nat.lt_irrefl _ h).elim) (fun h => (Nat.lt_irrefl _ h).elim)
    (fun v hv => ⟨(hC₁ v hv).measurable,hC₁ v hv,fun h => (Nat.lt_irrefl _ h).elim,fun h => (Nat.lt_irrefl _ h).elim⟩) hYM hEq

set_option maxHeartbeats 850000 in
/-- The spatial Duhamel estimate can be summed in the actual finite
coefficient norm with one common integrable source cap. All relative
heat transports are performed before the weighted norm is taken. -/
theorem taggedThirdRemainder4_retained_volterra {p : ℕ} (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Type} {L ε t A h B : ℝ} [Fact (0 < L)],
      0 < ε → 0 < t → 0 ≤ A → 0 ≤ h → 0 ≤ B →
      ∀ (S : Finset I) (f₀ : I → (Fin 5 → PAMTorus L) → ℂ) (f : I → ℝ → (Fin 5 → PAMTorus L) → ℂ)
        (F₁ : I → (Fin 6 → PAMTorus L) → ℂ),
      (∀ j ∈ S, Continuous (f₀ j)) → (∀ j ∈ S, ∀ v ∈ Ioo 0 t, Continuous (f j v)) →
      let r := wilsonLogRadius ε
      let T₀ (j : I) := wilsonExteriorHeatTransport (δ*(r t^2-ε^2)) (wilsonRelativeLift (f₀ j))
      let Y (j : I) (v : ℝ) := wilsonExteriorHeatTransport (δ*(r t^2-r v^2)) (wilsonRelativeLift (f j v))
      (∀ j ∈ S, Measurable ((Ioo 0 t ×ˢ (Set.univ : Set (Fin 6 → PAMTorus L))).indicator (uncurry (Y j)))) →
      (∀ j ∈ S, ∀ z, F₁ j z = T₀ j z + ∫ v in Ioo 0 t, Y j v z) →
      let N₀ (j : I) := aritySpatialScale ε 3 * endpointAnchoredNorm ε p (wilsonRelativeLift (f₀ j))
      let N (j : I) (v : ℝ) := aritySpatialScale (r v) 3 * endpointAnchoredNorm (r v) p (wilsonRelativeLift (f j v))
      let N' (j : I) (v : ℝ) := (Ioo 0 t).indicator (N j) v
      (∀ j ∈ S, Measurable (N' j)) →
      (∑ j ∈ S, N₀ j) ≤ ENNReal.ofReal (A*h^2) →
      (∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioo 0 t)), (∑ j ∈ S, N j v) ≤ ENNReal.ofReal (A*taggedThirdSource h B ε v)) →
      (∑ j ∈ S, aritySpatialScale (r t) 3 * endpointAnchoredNorm (r t) p (F₁ j)).toReal ≤
        C*A*(h^2*arityKernel p 3 t+∫ s in (0:ℝ)..t, arityKernel p 3 (t-s)*taggedThirdSource h B ε s) := by
  obtain ⟨C,hC,hV⟩ := taggedThirdRemainder4_weighted_volterra hp hδ
  refine ⟨C,hC,?_⟩
  intro I L ε t A h B hL hε ht hA hh hB S f₀ f F₁ hF₀ hF r T₀ Y hYM hEq N₀ N N' hNM h₀ hSrc
  let k (v : ℝ) := C*arityKernel p 3 v
  let H := fun v => A*taggedThirdSource h B ε v
  let E := C*arityKernel p 3 t*(A*h^2)
  let W₁ (j : I) := aritySpatialScale (r t) 3 * endpointAnchoredNorm (r t) p (F₁ j)
  have hk : Continuous k := continuous_const.mul (wilsonArityKernel_continuous p 3)
  have hk₀ (v : ℝ) : 0 ≤ k v := by dsimp [k,arityKernel]; positivity
  have hH : Continuous H := by unfold H taggedThirdSource; fun_prop
  have hH₀ (v : ℝ) (_ : v ∈ Icc 0 t) : 0 ≤ H v := by unfold H taggedThirdSource; positivity
  have hE : 0 ≤ E := by unfold E arityKernel; positivity
  have hA₀ : ∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioo 0 t)), v ∈ Ioo 0 t := ae_restrict_mem measurableSet_Ioo
  have hS : ∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioo 0 t)), (∑ j ∈ S, N' j v) ≤ ENNReal.ofReal (H v) := by
    filter_upwards [hA₀,hSrc] with v hv h
    simpa only [N',indicator_of_mem hv] using h
  have hV' (j : I) (hj : j ∈ S) : W₁ j ≤ ENNReal.ofReal (k t)*N₀ j +
      ∫⁻ v in Ioo 0 t, ENNReal.ofReal (k (t-v))*N' j v := by
    refine (hV (L := L) hε ht (f₀ j) (f j) (F₁ j) (hF₀ j hj) (hF j hj) (hYM j hj) (hEq j hj)).trans_eq ?_
    apply congrArg (ENNReal.ofReal (k t)*N₀ j + ·)
    exact lintegral_congr_ae (hA₀.mono fun v hv => by simp only [N',indicator_of_mem hv,k,N,r])
  have h₀' : ENNReal.ofReal (k t)*(∑ j ∈ S, N₀ j) ≤ ENNReal.ofReal E := by
    rw [show E=k t*(A*h^2) from rfl, ENNReal.ofReal_mul (hk₀ t)]
    exact mul_le_mul_left' h₀ _
  have h := finiteDuhamel_volterra S ht.le k (ENNReal.ofReal (k t)) W₁ N₀ N' hk hk₀ hNM hV' H hH hH₀ hS E hE h₀'
  have hChange : (∫ s in (0:ℝ)..t, k s * H (t-s)) = ∫ s in (0:ℝ)..t, k (t-s)*H s := by
    have hShift := intervalIntegral.integral_comp_sub_left (f := fun s => k s * H (t-s)) (a := 0) (b := t) t
    simpa only [sub_self,sub_zero,sub_sub_cancel] using hShift.symm
  rw [hChange] at h
  refine h.trans_eq ?_
  simp only [k,H,E,show ∀ x y : ℝ, (C*x)*(A*y) = (C*A)*(x*y) from fun x y => by ring,
    intervalIntegral.integral_const_mul]
  ring

end PAM4D
