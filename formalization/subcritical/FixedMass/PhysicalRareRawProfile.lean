import FixedMass.PhysicalRareRawTensorMGF
import FixedMass.RareWeightedProbeFamily
import FixedMass.PhysicalCoarsePointGaussian

/-! The countable physical raw tests satisfy the full rational-family
mgf input of rare profile selection. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 2600000 in
theorem physicalRareRaw_rational_profile_inputs
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (r ε : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hPeriod : Tendsto (fun i ↦ 1/r i) atTop atTop)
    (hε : ∀ i, 0 < ε i) (hε₁ : ∀ᶠ i in atTop, ε i < 1)
    (N : ℕ → ℕ) (Q : ∀ i, Fin (N i) → ScreeningRadius)
    (strength : ℝ) (f k : ℕ → Coordinates 4 → ℝ)
    (hf : ∀ j, Measurable (f j)) (hk : ∀ j, Measurable (k j))
    (hfi : ∀ j, Integrable (f j)) (hki : ∀ j, Integrable (k j))
    (s t : ℕ → ℕ → ℝ) (s₀ t₀ : ℕ → ℝ) (hs : ∀ j i, 0 < s j i) (ht : ∀ j i, 0 < t j i)
    (hs₀ : ∀ j, 0 < s₀ j) (ht₀ : ∀ j, 0 < t₀ j)
    (hSLim : ∀ j, Tendsto (s j) atTop (𝓝 (s₀ j))) (hTLim : ∀ j, Tendsto (t j) atTop (𝓝 (t₀ j)))
    (hWindow : ∀ A : Finset ℕ, ∃ τ T R : ℝ, 0 < τ ∧ 0 < T ∧ 0 ≤ R ∧
      (∀ᶠ i in atTop, ∀ j ∈ A, s j i ∈ Icc τ T ∧ t j i ∈ Icc τ T) ∧
      (∀ j ∈ A, ∀ y, R < ‖y‖ → f j y = 0) ∧ (∀ j ∈ A, ∀ y, R < ‖y‖ → k j y = 0))
    (u v : ℕ → EuclideanRealL2) (hu : ∀ j, ⇑(u j) =ᵐ[volume] f j) (hv : ∀ j, ⇑(v j) =ᵐ[volume] k j)
    {v₀ : ℝ} (hVariance : strength^2 ≤ v₀) :
    let L (n : ℕ) := logCutoff (ε n)
    let μ (n : ℕ) := physicalScreeningProductLaw P (L n) (Q n)
    let F (j n : ℕ) := letI : Fact (0 < (1:ℝ)/r n) := ⟨one_div_pos.mpr (hr n)⟩
      unitCoarseDilatedHeatProfile (r := r n) (hs j n) (f j) (hf j) (hfi j)
    let K (j n : ℕ) := letI : Fact (0 < (1:ℝ)/r n) := ⟨one_div_pos.mpr (hr n)⟩
      unitCoarseDilatedHeatProfile (r := r n) (ht j n) (k j) (hk j) (hki j)
    let ψ (j n : ℕ) := (r n)⁻¹^2 • (F j n*K j n)
    let X (n : ℕ) (ω : Ω × (Fin (N n) → UnitTorusCandidate)) (j : ℕ) :=
      microscopicGaussianPairing φ W (ε n) (coupling strength (ε n)) (ψ j n) ω.1
    let U (j : ℕ) := rareLinearDiagonal (hs₀ j) (t₀ j) (u j) (v j)
    (∀ (A : Finset ℕ) (c : A → ℚ) n θ,
      Integrable (fun ω ↦ Real.exp ((θ*L n)*∑ j : A,(c j : ℝ)*X n ω j)) (μ n)) ∧
    (∀ (A : Finset ℕ) (c : A → ℚ) (θ η : ℝ), 0 < η → ∀ᶠ n in atTop,
      mgf (fun ω ↦ ∑ j : A,(c j : ℝ)*X n ω j) (μ n) (θ*L n) ≤
        Real.exp ((θ^2*(v₀*‖∑ j : A,(c j : ℝ) • U j‖^2)/2+η)*L n)) := by
  intro L μ F K ψ X U
  have hSum (A : Finset ℕ) (c : A → ℚ) (n : ℕ) (z : Ω × (Fin (N n) → UnitTorusCandidate)) :
      (∑ j : A,(c j : ℝ)*X n z j) =
        microscopicGaussianPairing φ W (ε n) (coupling strength (ε n))
          (diagonalTensorTest (fun j : A ↦ (r n)⁻¹^2*(c j : ℝ)) (fun j ↦ F j n) (fun j ↦ K j n)) z.1 := by
    dsimp only [X]
    rw [← microscopicGaussianPairing_finset_sum φ W (ε n) (coupling strength (ε n)) Finset.univ
      (fun j : A ↦ (c j : ℝ)) (fun j ↦ ψ j n) z.1]
    congr 1
    ext x
    simp only [diagonalTensorTest,ContinuousMap.sum_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
      smul_eq_mul,ψ]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  constructor
  · intro A c n θ
    let Φ := diagonalTensorTest (fun j : A ↦ (r n)⁻¹^2*(c j : ℝ)) (fun j ↦ F j n) (fun j ↦ K j n)
    have hI := integrable_exp_microscopicGaussianPairing φ W (hε n) (coupling strength (ε n)) Φ (θ*L n)
    have hMP := measurePreserving_physicalScreeningProductLaw_fst P (L n) (Q n)
    exact ((hMP.integrable_comp hI.aestronglyMeasurable).2 hI).congr (.of_forall fun z ↦ by
      dsimp only [Function.comp_apply,Φ]
      rw [hSum A c n z])
  · intro A c θ η hη
    obtain ⟨τ,T,R,hτ,hT,hR,hW,hF,hK⟩ := hWindow A
    have hM := eventually_mgf_physicalRareRawTensor_le φ W r ε hr hPeriod hε hε₁ N Q θ strength
      (fun j : A ↦ (c j : ℝ)) (fun j ↦ f j) (fun j ↦ k j)
      (fun j ↦ hf j) (fun j ↦ hk j) (fun j ↦ hfi j) (fun j ↦ hki j) (fun j ↦ s j) (fun j ↦ t j)
      (fun j ↦ s₀ j) (fun j ↦ t₀ j) (fun j ↦ hs j) (fun j ↦ ht j) (fun j ↦ hs₀ j) (fun j ↦ ht₀ j)
      (fun j ↦ hSLim j) (fun j ↦ hTLim j) hτ hT hR (hW.mono fun _ hn j ↦ hn j j.2)
      (fun j ↦ hF j j.2) (fun j ↦ hK j j.2) (fun j ↦ u j) (fun j ↦ v j)
      (fun j ↦ hu j) (fun j ↦ hv j) hVariance hη
    filter_upwards [hM] with n hn
    have he := funext (hSum A c n)
    rw [he]
    exact hn

end FixedMass
