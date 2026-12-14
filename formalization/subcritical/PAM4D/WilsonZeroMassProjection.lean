import PAM4D.WilsonCompleteWeightedTransport

/-!
# Exact even zero-mass projection at a moving heat radius
-/

open Function MeasureTheory Finset Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)] {n : ℕ}
local notation "T" => PAMTorus L
local notation "Z" => (Fin n → T)

theorem wilsonCompactDiagonalProfile4_continuous {t : ℝ} (ht : 0 < t) :
    Continuous (compactDiagonalProfile4 (n := n) L t) := by
  have hp := uvCompactTorusHeat4_continuous (L := L) ht
  have h : Continuous (fun q : Z × T ↦ compactTorusHeat4 L t q.2 *
      ∏ j, compactTorusHeat4 L t (q.1 j - q.2)) :=
    (hp.comp continuous_snd).mul (continuous_finset_prod _ fun j _ ↦
      hp.comp (((continuous_apply j).comp continuous_fst).sub continuous_snd))
  simpa only [compactDiagonalProfile4, Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := (volume : Measure T)) h isCompact_univ)

theorem wilsonCompactDiagonalProfile4_even (t : ℝ) (z : Z) :
    compactDiagonalProfile4 L t (-z) = compactDiagonalProfile4 L t z := by
  have hN : MeasurePreserving (MeasurableEquiv.neg T) volume volume := by
    change MeasurePreserving (fun x : T ↦ -x) volume volume
    rw [volume_pi]
    exact measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
      (fun _ ↦ (volume : Measure (AddCircle L)))
      (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))
  unfold compactDiagonalProfile4
  rw [← hN.integral_comp']
  apply integral_congr_ae
  refine .of_forall fun y ↦ ?_
  have h (x z : T) : -x - -z = -(x - z) := by abel
  change compactTorusHeat4 L t (-y) * (∏ j, compactTorusHeat4 L t (-(z j) - -y)) = _
  simp only [h, compactTorusHeat4_neg]

def wilsonRelativeZeroMass (τ : ℝ) (f : Z → ℂ) (z : Z) : ℂ :=
  f z - compactDiagonalProjection4 L τ f z

theorem wilsonRelativeZeroMass_continuous {τ : ℝ} (hτ : 0 < τ) {f : Z → ℂ} (hf : Continuous f) :
    Continuous (wilsonRelativeZeroMass τ f) :=
  hf.sub (continuous_const.mul (Complex.continuous_ofReal.comp (wilsonCompactDiagonalProfile4_continuous hτ)))

theorem wilsonRelativeZeroMass_measurable (τ : ℝ) {f : Z → ℂ} (hf : Measurable f) :
    Measurable (wilsonRelativeZeroMass τ f) :=
  hf.sub (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
    (compactDiagonalProfile4_measurable L τ)))

theorem wilsonRelativeZeroMass_even (τ : ℝ) {f : Z → ℂ} (hf : ∀ z, f (-z) = f z) :
    ∀ z, wilsonRelativeZeroMass τ f (-z) = wilsonRelativeZeroMass τ f z := by
  intro z
  simp only [wilsonRelativeZeroMass, compactDiagonalProjection4, hf, wilsonCompactDiagonalProfile4_even]

theorem wilsonRelativeZeroMass_integral {τ : ℝ} (hτ : 0 < τ) {f : Z → ℂ} (hf : Integrable f) :
    (∫ z, wilsonRelativeZeroMass τ f z) = 0 := by
  have hC : Continuous (compactDiagonalProjection4 L τ f) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (wilsonCompactDiagonalProfile4_continuous hτ))
  have hInt : Integrable (compactDiagonalProjection4 L τ f) :=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold wilsonRelativeZeroMass
  rw [integral_sub hf hInt, compactDiagonalProjection4_integral L hτ f, sub_self]

theorem wilsonRelativeZeroMass_heatTransport {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : Z → ℂ} (hf : Measurable f) (hFC : Continuous f) :
    wilsonRelativeZeroMass (a + b) (compactRelativeSmoothing4 L a f) =
      compactRelativeSmoothing4 L a (wilsonRelativeZeroMass b f) := by
  let F : C(Z, ℂ) := ⟨f, hFC⟩
  have hB (z : Z) : ‖f z‖ ≤ ‖F‖ := F.norm_coe_le_norm z
  unfold wilsonRelativeZeroMass
  rw [compactDiagonalProjection4_transport L ha hb f hf hB]
  funext x
  let p (z : Z) : ℂ := compactDiagonalProfile4 L a (x - z)
  have hp : Continuous p := Complex.continuous_ofReal.comp
    ((wilsonCompactDiagonalProfile4_continuous ha).comp (continuous_const.sub continuous_id))
  have hQ : Continuous (compactDiagonalProjection4 L b f) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (wilsonCompactDiagonalProfile4_continuous hb))
  have hfI : Integrable (fun z ↦ p z * f z) :=
    (hp.mul hFC).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hQI : Integrable (fun z ↦ p z * compactDiagonalProjection4 L b f z) :=
    (hp.mul hQ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ z, p z * f z) - (∫ z, p z * compactDiagonalProjection4 L b f z) =
    ∫ z, p z * (f z - compactDiagonalProjection4 L b f z)
  simp only [mul_sub, integral_sub hfI hQI]

theorem wilsonRelativeZeroMass_duhamel {S : Type*} [MeasurableSpace S] (ν : Measure S) [SFinite ν]
    (τ : ℝ) (F₀ F₁ : Z → ℂ) (Y : S → Z → ℂ) (hF₀ : Integrable F₀)
    (hY : Integrable (uncurry Y) (ν.prod volume))
    (hYz : ∀ z, Integrable (fun s ↦ Y s z) ν)
    (hD : ∀ z, F₁ z = F₀ z + ∫ s, Y s z ∂ν) (z : Z) :
    wilsonRelativeZeroMass τ F₁ z =
      wilsonRelativeZeroMass τ F₀ z + ∫ s, wilsonRelativeZeroMass τ (Y s) z ∂ν := by
  have hY₀ : Integrable (fun z ↦ ∫ s, Y s z ∂ν) :=
    hY.integral_prod_right
  have hY₁ : Integrable (fun s ↦ ∫ z : Z, Y s z) ν := hY.swap.integral_prod_right
  have hMass : (∫ z, F₁ z) = (∫ z, F₀ z) + ∫ s, (∫ z : Z, Y s z) ∂ν := by
    rw [funext hD, integral_add hF₀ hY₀, ← integral_integral_swap hY]
  let d : ℂ := compactDiagonalProfile4 L τ z
  unfold wilsonRelativeZeroMass compactDiagonalProjection4
  rw [hD z, hMass]
  change F₀ z + (∫ s, Y s z ∂ν) - ((∫ z, F₀ z) + ∫ s, (∫ z : Z, Y s z) ∂ν) * d =
    F₀ z - (∫ z, F₀ z) * d + ∫ s, (Y s z - (∫ z : Z, Y s z) * d) ∂ν
  rw [integral_sub (hYz z) (hY₁.mul_const d), integral_mul_const]
  ring

end PAM4D
