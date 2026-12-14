import PAM4D.NoiseGrowingEnvelope
import PAM4D.NoisePhysicalScaling
import PAM4D.BridgeTransferSobolev

/-! Whole-space and growing torus comparison for the fields coupled by common white noise. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

namespace PAM4D

def bridgeNoisePotential {X Ω : Type*} (g d : ℝ) (ξ : X → Ω → ℝ) (ω : Ω) (x : X) : ℂ :=
  (g * ξ x ω + d : ℝ)

/-- A sample with continuous spatial paths gives a measurable potential. -/
theorem bridgeNoisePotential_measurable {X Ω : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (g d : ℝ)
    {ξ : X → Ω → ℝ} {ω : Ω} (h : Continuous (fun x => ξ x ω)) :
    Measurable (bridgeNoisePotential g d ξ ω) :=
  Complex.continuous_ofReal.measurable.comp
    (((continuous_const : Continuous (fun _ : X => g)).mul h).add
      (continuous_const : Continuous (fun _ : X => d))).measurable

private theorem bridgeNoisePotential_norm_le {X Ω : Type*} (g d : ℝ) (ξ : X → Ω → ℝ) (ω : Ω) (x : X) :
    ‖bridgeNoisePotential g d ξ ω x‖ ≤ |g * ξ x ω| + |d| := by
  rw [bridgeNoisePotential, Complex.norm_real, Real.norm_eq_abs]
  exact abs_add_le _ _

private theorem periodCell_torusRepresentative {L : ℝ} [Fact (0 < L)] (z : PAMTorus L) :
    torusRepresentative4 L z ∈ periodCell L := by
  rw [periodCell_eq_pi (Fact.out : 0 < L)]
  exact mem_pi.mpr fun i _ => by
    simpa only [torusRepresentative4, zero_add] using (AddCircle.measurableEquivIco L 0 (z i)).2

/-- Any deterministic comparison controlled by the local agreement and
potential envelopes holds off an event with probability of order ε². -/
theorem coupledMollifiedBridgeTransfer_probability_of_envelopes
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) P)
    {R B K Λ D : ℝ} (hR : 0 ≤ R) (hB₀ : 0 ≤ B) (hK₀ : 0 ≤ K) (hΛ : 0 ≤ Λ)
    {φ : Coordinates 4 → ℝ} (hφ : Measurable φ) (hSupport : ∀ z, R < ‖z‖ → φ z = 0)
    (hB : ∀ z, |φ z| ≤ B) (hK : ∀ z w, |φ z - φ w| ≤ K * dist z w)
    {coupling δ : ℝ} (hcoup : |coupling| ≤ Λ)
    (compare : (ε : ℝ) → (PAMTorus (bridgeGrowingPeriod ε) → ℂ) → (Space4 → ℂ) → ℝ)
    (hDet : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let a := 330 * Λ * physicalNoiseScale R B K
      ∀ (U : PAMTorus (bridgeGrowingPeriod ε) → ℂ) (V : Space4 → ℂ), Measurable U → Measurable V →
        (∀ z, ‖U z‖ ≤ (a + D) * bridgeGrowingPeriod ε) →
        (∀ z, ‖V z‖ ≤ (a + D) * bridgeGrowingPeriod ε + a * ‖z‖) →
        (∀ z, ‖z‖ < bridgeGrowingPeriod ε / 8 → U (torusProjection4 (bridgeGrowingPeriod ε) z) = V z) →
        compare ε U V < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (hε : 0 < ε) (hL : 1 ≤ bridgeGrowingPeriod ε),
      let L := bridgeGrowingPeriod ε
      letI : Fact (0 < L) := ⟨bridgeGrowingPeriod_pos hε⟩
      let hm := realMollifierDilation4_measurable ε hφ
      let hs := realMollifierDilation4_support hε hSupport
      let hb := realMollifierDilation4_abs_bound hε hB
      let hr : 0 ≤ ε * R := mul_nonneg hε.le hR
      ∀ (ξE : Coordinates 4 → Ω → ℝ) (ξT : PAMTorus L → Ω → ℝ),
        (∀ x, ξE x =ᵐ[P] W.evaluate (euclideanMollifierNoiseTest hm hs hb x)) →
        (∀ z, ξT z =ᵐ[P] (centeredPeriodicWhiteNoise W L).evaluate
          (mollifierNoiseTest (torusRealMollifier_measurable hL hr hm hs)
            (torusRealMollifier_abs_le hL hr hs hb) z)) →
        (∀ ω, Continuous (fun x => ξE x ω)) → (∀ ω, Continuous (fun z => ξT z ω)) →
        ∀ d : ℝ, |d| ≤ D * L →
          let g := coupling / Real.sqrt (-Real.log ε)
          P {ω | δ ≤ compare ε (bridgeNoisePotential g d ξT ω) (bridgeNoisePotential g d ξE ω)} ≤
            ENNReal.ofReal (C * ε ^ 2) := by
  let S := physicalNoiseScale R B K
  let a := 330 * Λ * S
  have hS : 0 < S := physicalNoiseScale_pos hR hB₀ hK₀
  have ha : 0 ≤ a := by dsimp [a]; positivity
  obtain ⟨C, hC, hEnv⟩ := whiteNoiseGrowingEnvelope_of_test_bounds W
  refine ⟨C, hC, ?_⟩
  have hSmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < Real.exp (-1) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (Real.exp_pos _))
  have hLarge : ∀ᶠ ε : ℝ in 𝓝[>] 0, 4 * (3 + R) + 1 ≤ bridgeGrowingPeriod ε :=
    bridgeGrowingPeriod_tendsto.eventually_ge_atTop _
  filter_upwards [hSmall, hLarge, hDet] with ε hsmall hlarge hdet
  intro hε hL
  dsimp only []
  let L := bridgeGrowingPeriod ε
  letI : Fact (0 < L) := ⟨bridgeGrowingPeriod_pos hε⟩
  let hm := realMollifierDilation4_measurable ε hφ
  let hs := realMollifierDilation4_support hε hSupport
  let hb := realMollifierDilation4_abs_bound hε hB
  let hr : 0 ≤ ε * R := mul_nonneg hε.le hR
  intro ξE ξT hE hTorus hEc hTc d hd
  let g := coupling / Real.sqrt (-Real.log ε)
  let liftT (x : Coordinates 4) (ω : Ω) := ξT (torusProjection4 L x) ω
  let U (ω : Ω) := bridgeNoisePotential g d ξT ω
  let V (ω : Ω) := bridgeNoisePotential g d ξE ω
  have hε₁ : ε ≤ 1 := hsmall.le.trans ((Real.exp_le_one_iff).mpr (by norm_num))
  have hlog : 1 ≤ -Real.log ε := by
    have h := Real.log_lt_log hε hsmall
    rw [Real.log_exp] at h
    linarith
  have hClear : 3 * ε + ε * R < L / 2 := by
    have hMul := mul_le_mul_of_nonneg_right hε₁ (show 0 ≤ 3 + R by positivity)
    change 4 * (3 + R) + 1 ≤ L at hlarge
    nlinarith
  have hProj : Continuous (torusProjection4 L) :=
    continuous_pi fun i => QuotientAddGroup.continuous_mk.comp (continuous_apply i)
  let FE (x : Coordinates 4) := euclideanMollifierNoiseTest hm hs hb x
  let FT (x : Coordinates 4) := mollifierNoiseTest (torusRealMollifier_measurable hL hr hm hs)
    (torusRealMollifier_abs_le hL hr hs hb) (torusProjection4 L x)
  obtain ⟨hNormE, hDiffE⟩ := physicalEuclideanNoiseTest_bounds hε hR hB₀ hK₀ hφ hSupport hB hK
  obtain ⟨hNormT, hDiffT⟩ := physicalPeriodicNoiseTest_bounds hL hε hR hB₀ hK₀ hClear hφ hSupport hB hK
  let bad := {ω | ¬ ((∀ x, |g * ξE x ω| ≤ a * (L + ‖x‖)) ∧
      ∀ x ∈ periodCell L, |g * liftT x ω| ≤ a * L)}
  have hBad : P bad ≤ ENNReal.ofReal (C * ε ^ 2) :=
    hEnv (centeredPeriodicWhiteNoise W L) hε hε₁ hlog hΛ hS hcoup FE FT ξE liftT hE
      (fun x => hTorus (torusProjection4 L x)) hEc (fun ω => (hTc ω).comp hProj)
      hNormE hNormT (fun x y h => hDiffE x y h.le) (fun x y h => hDiffT x y h.le)
  let badEq := {ω | ¬ ∀ z : Coordinates 4, ‖z‖ + ε * R < L / 2 →
    ξE z ω = ξT (torusProjection4 L z) ω}
  have hBadEq : P badEq = 0 := ae_iff.mp
    (centeredPeriodicWhiteNoise_continuous_versions_ae_eq hL hr W hm hs hb ξE ξT hE hTorus hEc hTc)
  have hSub : {ω | δ ≤ compare ε (U ω) (V ω)} ⊆ bad ∪ badEq := by
    intro ω hω
    apply Classical.byContradiction
    intro hOff
    have hEnvω : (∀ x, |g * ξE x ω| ≤ a * (L + ‖x‖)) ∧
        ∀ x ∈ periodCell L, |g * liftT x ω| ≤ a * L :=
      Classical.not_not.mp (fun h => hOff (Or.inl h))
    have hEqω : ∀ z : Coordinates 4, ‖z‖ + ε * R < L / 2 →
        ξE z ω = ξT (torusProjection4 L z) ω :=
      Classical.not_not.mp (fun h => hOff (Or.inr h))
    have hU (z : PAMTorus L) : ‖U ω z‖ ≤ (a + D) * L := by
      have h := hEnvω.2 (torusRepresentative4 L z) (periodCell_torusRepresentative z)
      simp only [liftT, torusProjection4_representative] at h
      exact (bridgeNoisePotential_norm_le g d ξT ω z).trans ((add_le_add h hd).trans_eq (by ring))
    have hV (z : Coordinates 4) : ‖V ω z‖ ≤ (a + D) * L + a * ‖z‖ :=
      (bridgeNoisePotential_norm_le g d ξE ω z).trans
        ((add_le_add (hEnvω.1 z) hd).trans_eq (by ring))
    have hEq (z : Coordinates 4) (hz : ‖z‖ < L / 8) : U ω (torusProjection4 L z) = V ω z := by
      have hClear' : ‖z‖ + ε * R < L / 2 := by
        have hRprod := mul_le_mul_of_nonneg_right hε₁ hR
        have hLbox : 4 * (3 + R) + 1 ≤ L := hlarge
        linarith
      simp only [U, V, bridgeNoisePotential, hEqω z hClear']
    exact (not_le_of_gt (hdet (U ω) (V ω)
      (bridgeNoisePotential_measurable g d (hTc ω)) (bridgeNoisePotential_measurable g d (hEc ω)) hU hV hEq)) hω
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans (by rw [hBadEq, add_zero]; exact hBad))

/-- The two physical potentials have a simultaneous envelope and agree
on the comparison box, with one exceptional probability of order ε². -/
theorem coupledMollifiedPotential_envelope_probability
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) P)
    {R B K Λ D : ℝ} (hR : 0 ≤ R) (hB₀ : 0 ≤ B) (hK₀ : 0 ≤ K) (hΛ : 0 ≤ Λ)
    {φ : Coordinates 4 → ℝ} (hφ : Measurable φ) (hSupport : ∀ z, R < ‖z‖ → φ z = 0)
    (hB : ∀ z, |φ z| ≤ B) (hK : ∀ z w, |φ z - φ w| ≤ K * dist z w)
    {coupling : ℝ} (hcoup : |coupling| ≤ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (hε : 0 < ε) (hL : 1 ≤ bridgeGrowingPeriod ε),
      let L := bridgeGrowingPeriod ε
      letI : Fact (0 < L) := ⟨bridgeGrowingPeriod_pos hε⟩
      let hm := realMollifierDilation4_measurable ε hφ
      let hs := realMollifierDilation4_support hε hSupport
      let hb := realMollifierDilation4_abs_bound hε hB
      let hr : 0 ≤ ε * R := mul_nonneg hε.le hR
      ∀ (ξE : Coordinates 4 → Ω → ℝ) (ξT : PAMTorus L → Ω → ℝ),
        (∀ x, ξE x =ᵐ[P] W.evaluate (euclideanMollifierNoiseTest hm hs hb x)) →
        (∀ z, ξT z =ᵐ[P] (centeredPeriodicWhiteNoise W L).evaluate
          (mollifierNoiseTest (torusRealMollifier_measurable hL hr hm hs)
            (torusRealMollifier_abs_le hL hr hs hb) z)) →
        (∀ ω, Continuous (fun x => ξE x ω)) → (∀ ω, Continuous (fun z => ξT z ω)) →
        ∀ d : ℝ, |d| ≤ D * L →
          let a := 330 * Λ * physicalNoiseScale R B K
          let g := coupling / Real.sqrt (-Real.log ε)
          let U := bridgeNoisePotential g d ξT
          let V := bridgeNoisePotential g d ξE
          P {ω | ¬ ((∀ z, ‖U ω z‖ ≤ (a + D) * L) ∧
            (∀ z, ‖V ω z‖ ≤ (a + D) * L + a * ‖z‖) ∧
            (∀ z, ‖z‖ < L / 8 → U ω (torusProjection4 L z) = V ω z))} ≤
            ENNReal.ofReal (C * ε ^ 2) := by
  classical
  let a := 330 * Λ * physicalNoiseScale R B K
  let Good (ε : ℝ) (U : PAMTorus (bridgeGrowingPeriod ε) → ℂ) (V : Space4 → ℂ) : Prop :=
    (∀ z, ‖U z‖ ≤ (a + D) * bridgeGrowingPeriod ε) ∧
    (∀ z, ‖V z‖ ≤ (a + D) * bridgeGrowingPeriod ε + a * ‖z‖) ∧
    (∀ z, ‖z‖ < bridgeGrowingPeriod ε / 8 → U (torusProjection4 (bridgeGrowingPeriod ε) z) = V z)
  let compare (ε : ℝ) (U : PAMTorus (bridgeGrowingPeriod ε) → ℂ) (V : Space4 → ℂ) : ℝ :=
    if Good ε U V then 0 else 1
  have hDet : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (U : PAMTorus (bridgeGrowingPeriod ε) → ℂ) (V : Space4 → ℂ), Measurable U → Measurable V →
        (∀ z, ‖U z‖ ≤ (a + D) * bridgeGrowingPeriod ε) →
        (∀ z, ‖V z‖ ≤ (a + D) * bridgeGrowingPeriod ε + a * ‖z‖) →
        (∀ z, ‖z‖ < bridgeGrowingPeriod ε / 8 → U (torusProjection4 (bridgeGrowingPeriod ε) z) = V z) →
        compare ε U V < 1 := .of_forall fun _ _ _ _ _ hU hV hEq ↦ by
    simp [compare, show Good _ _ _ from ⟨hU, hV, hEq⟩]
  obtain ⟨C, hC, hProb⟩ := coupledMollifiedBridgeTransfer_probability_of_envelopes W (D := D)
    hR hB₀ hK₀ hΛ hφ hSupport hB hK hcoup compare hDet
  refine ⟨C, hC, ?_⟩
  filter_upwards [hProb] with ε hεProb
  intro hε hL
  dsimp only []
  intro ξE ξT hE hT hEc hTc d hd
  have h := hεProb hε hL ξE ξT hE hT hEc hTc d hd
  have hEq (U : PAMTorus (bridgeGrowingPeriod ε) → ℂ) (V : Space4 → ℂ) :
      (1 ≤ compare ε U V) ↔ ¬ Good ε U V := by
    by_cases h : Good ε U V <;> simp [compare, h]
  simpa only [hEq, Good, a] using h

/-- Quantitative comparison in probability for the physical mollified
white-noise pair, with the same deterministic shift on both sides. -/
theorem coupledMollifiedBridgeTransfer_probability
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) P)
    {R B K Λ D α p τ T : ℝ} (hR : 0 ≤ R) (hB₀ : 0 ≤ B) (hK₀ : 0 ≤ K) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D)
    {φ : Coordinates 4 → ℝ} (hφ : Measurable φ) (hSupport : ∀ z, R < ‖z‖ → φ z = 0)
    (hB : ∀ z, |φ z| ≤ B) (hK : ∀ z w, |φ z - φ w| ≤ K * dist z w)
    (hα : 0 < α) (hp : 1 < p) (hτ : 0 < τ) (hT : 0 < T)
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hχI : Integrable χ)
    (hχSupport : ∀ t, t ∉ Icc τ T → χ t = 0) {coupling δ : ℝ} (hcoup : |coupling| ≤ Λ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (hε : 0 < ε) (hL : 1 ≤ bridgeGrowingPeriod ε),
      let L := bridgeGrowingPeriod ε
      letI : Fact (0 < L) := ⟨bridgeGrowingPeriod_pos hε⟩
      let hm := realMollifierDilation4_measurable ε hφ
      let hs := realMollifierDilation4_support hε hSupport
      let hb := realMollifierDilation4_abs_bound hε hB
      let hr : 0 ≤ ε * R := mul_nonneg hε.le hR
      ∀ (ξE : Coordinates 4 → Ω → ℝ) (ξT : PAMTorus L → Ω → ℝ),
        (∀ x, ξE x =ᵐ[P] W.evaluate (euclideanMollifierNoiseTest hm hs hb x)) →
        (∀ z, ξT z =ᵐ[P] (centeredPeriodicWhiteNoise W L).evaluate
          (mollifierNoiseTest (torusRealMollifier_measurable hL hr hm hs)
            (torusRealMollifier_abs_le hL hr hs hb) z)) →
        (∀ ω, Continuous (fun x => ξE x ω)) → (∀ ω, Continuous (fun z => ξT z ω)) →
        ∀ d : ℝ, |d| ≤ D * L →
          let g := coupling / Real.sqrt (-Real.log ε)
          P {ω | δ ≤ (Real.sqrt |Real.log ε| / |coupling|) *
            bridgeTransferH7Norm (bridgeTransferWeightedCutoff α p χ
              (bridgeNoisePotential g d ξT ω) (bridgeNoisePotential g d ξE ω))} ≤
            ENNReal.ofReal (C * ε ^ 2) := by
  let a := 330 * Λ * physicalNoiseScale R B K
  have ha : 0 ≤ a := by
    dsimp only [a]
    exact mul_nonneg (by positivity) (physicalNoiseScale_pos hR hB₀ hK₀).le
  exact coupledMollifiedBridgeTransfer_probability_of_envelopes W (D := D) hR hB₀ hK₀ hΛ
    hφ hSupport hB hK hcoup
    (fun ε U V => (Real.sqrt |Real.log ε| / |coupling|) * bridgeTransferH7Norm (bridgeTransferWeightedCutoff α p χ U V))
    (bridgeTransferWeightedCutoff_H7_normalized_small (A := a + D) (b := a)
      (add_nonneg ha hD) ha hα hp hτ hT χ hχ hχI hχSupport coupling hδ)

end PAM4D
