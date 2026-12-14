import FixedMass.PhysicalRareIndexedLinearProfiles

/-! A choice of the lower-clock regime fixes the actual linear field;
both regimes give the indexed profile input on the full product law. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3500 in
theorem physicalRareIndexed_mode_profile_inputs
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c₀ strength H : ℝ} {k₀ : ℕ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hc₀ : 0 < c₀) (hstrength : 0 < strength)
    (hH : 0 ≤ H) (hk₀ : 1 ≤ k₀)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (d : RareRayleighScales) (p : RareWeightedProbeFamily)
    (r ε B C : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε₁ : ∀ n, ε n < 1)
    (hεlim : Tendsto ε atTop cutoffFilter)
    (hr : ∀ n, 0 < r n) (hPeriod : Tendsto (fun n ↦ 1/r n) atTop atTop) (hB : ∀ n, 0 ≤ B n)
    (hScale : ∀ᶠ n in atTop, r n ≤ 1)
    (N start : ℕ → ℕ) (hStart : ∀ n, start n ≤ N n) (q : ∀ n, Fin (N n) → ScreeningRadius)
    (mode : Bool) {v₀ : ℝ} (hVariance : strength^2 ≤ v₀) :
    let L (n : ℕ) := logCutoff (ε n)
    let ρ (n : ℕ) := (L n)^(-20:ℝ)*r n
    let hρ (n : ℕ) := mul_pos (Real.rpow_pos_of_pos (logCutoff_pos (hε n) (hε₁ n)) _) (hr n)
    let q' (n : ℕ) := q n ∘ Fin.castLE (hStart n)
    let μ (n : ℕ) := physicalScreeningProductLaw P (L n) (q n)
    let ν (n : ℕ) := physicalScreeningProductLaw P (L n) (q' n)
    let U (n : ℕ) := clampedScreeningInitial (hB n) strength (ε n) (C n)
      (φ.sample W (ε n)) (φ.measurable_sample W (ε n))
    let Pfull (n : ℕ) := physicalScreeningOnSchedulePrefix m hm (U n) (q n) (hStart n)
    let Pstart (n : ℕ) := physicalScreeningOnProduct m hm (U n) (q' n)
    let V (n : ℕ) := effectivePotential (cutoffGreen m ((ρ n)^2) hm (pow_pos (hρ n) 2)) ∘ (Pstart n).operator
    let hΔ (n : ℕ) := mul_pos hα (sq_pos_of_pos (hρ n))
    let Y (n : ℕ) w := kernelPair (V n w) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
    let F (i n : ℕ) := d.coarseLeft p hα r hr i n
    let K (i n : ℕ) := d.coarseRight p hα r hr i n
    let Vfull (n : ℕ) := effectivePotential (cutoffGreen m ((ρ n)^2) hm (pow_pos (hρ n) 2)) ∘ (Pfull n).operator
    let X (n : ℕ) (ω : Ω × (Fin (N n) → UnitTorusCandidate)) (i : ℕ) := if mode then
      (r n)⁻¹^2*centeredKernelStatistic (μ n)
        (physicalRareScreenedTensorPair 0 0 le_rfl le_rfl (F i n) (K i n) ∘ Vfull n) ω else
      microscopicGaussianPairing φ W (ε n) (coupling strength (ε n)) ((r n)⁻¹^2 • (F i n*K i n)) ω.1
    let D (j : ℕ) := d.weightedLinearDiagonal p hα j
    (mode = true →
      (∀ᶠ n in atTop, screeningScheduleInputReach (q' n)+ε n*φ.radius ≤ H*ρ n) ∧
      (∀ n, ∀ᵐ w ∂(μ n), physicalScreeningGapAt m hm (hρ n) δ ((Pfull n).operator w)) ∧
      (∀ᶠ n in atTop, ∀ᵐ w ∂(ν n), physicalScreeningGapAt m hm (hρ n) δ ((Pstart n).operator w)) ∧
      (∀ᶠ n in atTop, ∀ x : UnitTorus,
        (ν n) (physicalRoughKernelGood (hΔ n) (ρ n) (roughThreshold strength (L n) k₀) (V n) x)ᶜ ≤
          ENNReal.ofReal (Real.exp (-(c₀*(L n)*(roughThreshold strength (L n) k₀)^2)))) ∧
      Tendsto (fun n ↦ (L n : ℂ)*physicalTestedCovariance (ν n) (Y n) (Y n)) atTop (𝓝 (v₀ : ℂ))) →
    (∀ (A : Finset ℕ) (c : A → ℚ) n θ,
      Integrable (fun ω ↦ Real.exp ((θ*L n)*∑ j : A,(c j : ℝ)*X n ω j)) (μ n)) ∧
    (∀ (A : Finset ℕ) (c : A → ℚ) (θ η : ℝ), 0 < η → ∀ᶠ n in atTop,
      mgf (fun ω ↦ ∑ j : A,(c j : ℝ)*X n ω j) (μ n) (θ*L n) ≤
        Real.exp ((θ^2*(v₀*‖∑ j : A,(c j : ℝ) • D j‖^2)/2+η)*L n)) := by
  intro L ρ hρ q' μ ν U Pfull Pstart V hΔ Y F K Vfull X D hScreen
  cases mode
  · have h := physicalRareRaw_indexed_profile_inputs φ W d p hα r ε hr hPeriod hε
      (.of_forall hε₁) N q hVariance
    simpa only [X,Bool.false_eq_true,if_false] using h
  · obtain ⟨hReach,hGapfull,hGap,hRough,hCov⟩ := hScreen rfl
    have h := physicalRareScreened_indexed_profile_inputs hm hδ hα hc₀ hstrength hH hk₀ φ W d p L r ε B C
      (fun n ↦ logCutoff_pos (hε n) (hε₁ n)) (tendsto_logCutoff_atTop.comp hεlim) hr hPeriod hB
      (hScale.mono fun n hn ↦ ⟨hn,hε n⟩) N start hStart q ((sq_nonneg strength).trans hVariance)
      hReach hGapfull hGap hRough hCov
    simpa only [X,if_true] using h

end FixedMass
