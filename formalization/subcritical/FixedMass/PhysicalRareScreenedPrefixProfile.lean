import FixedMass.PhysicalRareScreenedProfile
import FixedMass.PhysicalCoarsePrefixMGF
import FixedMass.RareLinearTestWindows

/-! The screened start is read on the full candidate product. Its finite
linear combinations use the same total heat times as the raw start. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem physicalFullKernelCellPairing_congr_heat_time {Ω : Type*} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (h : s = t) (V : Ω → UnitTorusOperator)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (p : Ω) :
    physicalFullKernelCellPairing hs V ψ univ p = physicalFullKernelCellPairing ht V ψ univ p := by
  subst t
  rfl

set_option maxHeartbeats 3700000 in
theorem mgf_physicalRareScreenedPrefixTensor_eq_marginal
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    {n ℓ : ℕ} (h : ℓ ≤ n) {m ρ r α : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (hr : 0 < r)
    (hα : 0 < α) [Fact (0 < (1:ℝ)/r)]
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (L θ : ℝ)
    (a : I → ℝ) (f k : I → Coordinates 4 → ℝ)
    (hf : ∀ i, Measurable (f i)) (hk : ∀ i, Measurable (k i))
    (hfi : ∀ i, Integrable (f i)) (hki : ∀ i, Integrable (k i))
    (s t S T : I → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hS : ∀ i, 0 < S i) (hT : ∀ i, 0 < T i)
    (hClockS : ∀ i, S i = (α*ρ^2)/r^2+s i) (hClockT : ∀ i, T i = (α*ρ^2)/r^2+t i) :
    let V := physicalScreeningOnSchedulePrefix m hm U q h
    let V' := physicalScreeningOnProduct m hm U (q ∘ Fin.castLE h)
    let μ := physicalScreeningProductLaw P L q
    let ν := physicalScreeningProductLaw P L (q ∘ Fin.castLE h)
    let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
    let A (p : Ω × (Fin n → UnitTorusCandidate)) := effectivePotential K (V.operator p)
    let B (p : Ω × (Fin ℓ → UnitTorusCandidate)) := effectivePotential K (V'.operator p)
    let F (i : I) := unitCoarseDilatedHeatProfile (r := r) (hS i) (f i) (hf i) (hfi i)
    let G (i : I) := unitCoarseDilatedHeatProfile (r := r) (hT i) (k i) (hk i) (hki i)
    let ht₀ := mul_pos hα (sq_pos_of_pos hρ)
    let Ψ := physicalCoarseDilatedHeatTensorTest (r := r) a f k hf hk hfi hki hs ht
    let Z := physicalMixedHeatTensorFunctional (fun i ↦ r⁻¹^2*a i) F G
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    mgf (centeredKernelStatistic μ (Z ∘ A)) μ θ =
      mgf (centeredKernelStatistic ν (physicalFullKernelCellPairing ht₀ B Ψ univ)) ν θ := by
  intro V V' μ ν K A B F G ht₀ Ψ Z
  let Δ := (α*ρ^2)/r^2
  have hΔ : 0 < Δ := div_pos ht₀ (sq_pos_of_pos hr)
  have hTime : r^2*Δ = α*ρ^2 := by dsimp only [Δ]; field_simp [hr.ne']
  have hPair : physicalFullKernelCellPairing ht₀ A Ψ univ = Z ∘ A := by
    funext p
    have hPoint := physicalFullKernelCellPairing_dilatedHeatTensor_eq_mixedFunctional hr hΔ A
      a f k hf hk hfi hki S T (fun _ ↦ 0) (fun _ ↦ 0) s t hS hT
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hs ht
      (fun i ↦ (zero_add _).trans (hClockS i)) (fun i ↦ (zero_add _).trans (hClockT i)) p
    have hPairTime : physicalFullKernelCellPairing (mul_pos (sq_pos_of_pos hr) hΔ) A Ψ univ p =
        physicalFullKernelCellPairing ht₀ A Ψ univ p :=
      physicalFullKernelCellPairing_congr_heat_time (mul_pos (sq_pos_of_pos hr) hΔ) ht₀ hTime A Ψ p
    rw [← hPairTime]
    simpa only [F,G,Ψ,Z,Function.comp_apply,mul_zero] using hPoint
  rw [← hPair]
  exact mgf_physicalScreeningPrefix_processedPairing_eq_marginal h hm hρ ht₀ U q L θ Ψ

set_option maxHeartbeats 5700000 in
set_option maxRecDepth 3500 in
theorem physicalRareScreenedPrefix_rational_profile_inputs
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c₀ strength H : ℝ} {k₀ : ℕ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hc₀ : 0 < c₀) (hstrength : 0 < strength)
    (hH : 0 ≤ H) (hk₀ : 1 ≤ k₀)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (L r ε B C : ℕ → ℝ) (hL₀ : ∀ n, 0 < L n) (hL : Tendsto L atTop atTop)
    (hr : ∀ n, 0 < r n) (hPeriod : Tendsto (fun n ↦ 1/r n) atTop atTop) (hB : ∀ n, 0 ≤ B n)
    (hScales : ∀ᶠ n in atTop, r n ≤ 1 ∧ 0 < ε n)
    (N kstart : ℕ → ℕ) (hStart : ∀ n, kstart n ≤ N n) (q : ∀ n, Fin (N n) → ScreeningRadius)
    (f k : ℕ → Coordinates 4 → ℝ)
    (F K : ℕ → ℝ≥0) (hF : ∀ j, LipschitzWith (F j) (f j)) (hK : ∀ j, LipschitzWith (K j) (k j))
    (hfc : ∀ j, HasCompactSupport (f j)) (hkc : ∀ j, HasCompactSupport (k j))
    (s t S T : ℕ → ℕ → ℝ) (s₀ t₀ : ℕ → ℝ)
    (hs : ∀ j n, 0 < s j n) (ht : ∀ j n, 0 < t j n) (hS : ∀ j n, 0 < S j n) (hT : ∀ j n, 0 < T j n)
    (hs₀ : ∀ j, 0 < s₀ j) (ht₀ : ∀ j, 0 < t₀ j)
    (hSLim : ∀ j, Tendsto (s j) atTop (𝓝 (s₀ j))) (hTLim : ∀ j, Tendsto (t j) atTop (𝓝 (t₀ j)))
    (u v : ℕ → EuclideanRealL2) (hu : ∀ j, ⇑(u j) =ᵐ[volume] f j) (hv : ∀ j, ⇑(v j) =ᵐ[volume] k j)
    {v₀ : ℝ} (hVariance : 0 ≤ v₀) :
    let ρ (n : ℕ) := (L n)^(-20:ℝ)*r n
    let hρ (n : ℕ) := mul_pos (Real.rpow_pos_of_pos (hL₀ n) _) (hr n)
    let q' (n : ℕ) := q n ∘ Fin.castLE (hStart n)
    let μ (n : ℕ) := physicalScreeningProductLaw P (L n) (q n)
    let ν (n : ℕ) := physicalScreeningProductLaw P (L n) (q' n)
    let U (n : ℕ) := clampedScreeningInitial (hB n) strength (ε n) (C n)
      (φ.sample W (ε n)) (φ.measurable_sample W (ε n))
    let Pfull (n : ℕ) := physicalScreeningOnSchedulePrefix m hm (U n) (q n) (hStart n)
    let Pstart (n : ℕ) := physicalScreeningOnProduct m hm (U n) (q' n)
    let V (n : ℕ) := effectivePotential (cutoffGreen m ((ρ n)^2) hm (pow_pos (hρ n) 2)) ∘ (Pstart n).operator
    let hΔ (n : ℕ) := mul_pos hα (sq_pos_of_pos (hρ n))
    let Y (n : ℕ) p := kernelPair (V n p) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
    let F₀ (j n : ℕ) := letI : Fact (0 < (1:ℝ)/r n) := ⟨one_div_pos.mpr (hr n)⟩
      unitCoarseDilatedHeatProfile (r := r n) (hS j n) (f j) (hF j).continuous.measurable
        ((hF j).continuous.integrable_of_hasCompactSupport (hfc j))
    let K₀ (j n : ℕ) := letI : Fact (0 < (1:ℝ)/r n) := ⟨one_div_pos.mpr (hr n)⟩
      unitCoarseDilatedHeatProfile (r := r n) (hT j n) (k j) (hK j).continuous.measurable
        ((hK j).continuous.integrable_of_hasCompactSupport (hkc j))
    let Vfull (n : ℕ) := effectivePotential (cutoffGreen m ((ρ n)^2) hm (pow_pos (hρ n) 2)) ∘ (Pfull n).operator
    let X (n : ℕ) ω (j : ℕ) := (r n)⁻¹^2*centeredKernelStatistic (μ n)
      (physicalRareScreenedTensorPair 0 0 le_rfl le_rfl (F₀ j n) (K₀ j n) ∘ Vfull n) ω
    let D (j : ℕ) := rareLinearDiagonal (hs₀ j) (t₀ j) (u j) (v j)
    (∀ j, ∀ᶠ n in atTop, S j n = (α*(ρ n)^2)/(r n)^2+s j n ∧
      T j n = (α*(ρ n)^2)/(r n)^2+t j n) →
    (∀ᶠ n in atTop, screeningScheduleInputReach (q' n)+ε n*φ.radius ≤ H*ρ n) →
    (∀ n, ∀ᵐ p ∂(μ n), physicalScreeningGapAt m hm (hρ n) δ ((Pfull n).operator p)) →
    (∀ᶠ n in atTop, ∀ᵐ p ∂(ν n), physicalScreeningGapAt m hm (hρ n) δ ((Pstart n).operator p)) →
    (∀ᶠ n in atTop, ∀ x : UnitTorus,
      (ν n) (physicalRoughKernelGood (hΔ n) (ρ n) (roughThreshold strength (L n) k₀) (V n) x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c₀*(L n)*(roughThreshold strength (L n) k₀)^2)))) →
    Tendsto (fun n ↦ (L n : ℂ)*physicalTestedCovariance (ν n) (Y n) (Y n)) atTop (𝓝 (v₀ : ℂ)) →
    (∀ (A : Finset ℕ) (c : A → ℚ) n θ,
      Integrable (fun ω ↦ Real.exp ((θ*L n)*∑ j : A,(c j : ℝ)*X n ω j)) (μ n)) ∧
    (∀ (A : Finset ℕ) (c : A → ℚ) (θ η : ℝ), 0 < η → ∀ᶠ n in atTop,
      mgf (fun ω ↦ ∑ j : A,(c j : ℝ)*X n ω j) (μ n) (θ*L n) ≤
        Real.exp ((θ^2*(v₀*‖∑ j : A,(c j : ℝ) • D j‖^2)/2+η)*L n)) := by
  intro ρ hρ q' μ ν U Pfull Pstart V hΔ Y F₀ K₀ Vfull X D hClock hReach hGapfull hGap hRough hCov
  letI (n : ℕ) : IsProbabilityMeasure (μ n) := physicalScreeningProductLaw_isProbabilityMeasure P (L n) (q n)
  apply physicalRareScreened_rational_profile_inputs μ L ρ hρ hm hδ Pfull hGapfull
    (fun _ n ↦ (r n)⁻¹^2) F₀ K₀ (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) D
  intro A c θ η hη
  obtain ⟨τ,T₀,R,hτ,hT₀,hR,hWindow,hSuppF,hSuppK⟩ := exists_rareLinearTest_finite_window
    f k hfc hkc s t s₀ t₀ hs₀ ht₀ hSLim hTLim A
  have hBound := eventually_mgf_physicalRareScreenedTensor_le hm hδ hα hc₀ hstrength hH hk₀
    φ W L r ε B C hL₀ hL hr hPeriod hB hScales kstart q' hτ hT₀ hR
    (fun j : A ↦ (c j : ℝ)) (fun j ↦ f j) (fun j ↦ k j)
    (fun j ↦ (hF j).continuous.measurable) (fun j ↦ (hK j).continuous.measurable)
    (fun j ↦ (hF j).continuous.integrable_of_hasCompactSupport (hfc j))
    (fun j ↦ (hK j).continuous.integrable_of_hasCompactSupport (hkc j))
    (fun j ↦ hSuppF j j.2) (fun j ↦ hSuppK j j.2) (fun j ↦ F j) (fun j ↦ K j)
    (fun j ↦ hF j) (fun j ↦ hK j) (fun j ↦ s j) (fun j ↦ t j) (fun j ↦ s₀ j) (fun j ↦ t₀ j)
    (fun j ↦ hs j) (fun j ↦ ht j) (fun j ↦ hs₀ j) (fun j ↦ ht₀ j)
    (fun j ↦ hSLim j) (fun j ↦ hTLim j) (hWindow.mono fun _ hn j ↦ hn j j.2)
    (fun j ↦ u j) (fun j ↦ v j) (fun j ↦ hu j) (fun j ↦ hv j)
    (θ := θ) hη hVariance hReach hGap hRough hCov
  have hWhen : ∀ᶠ n in atTop, ∀ j ∈ A, S j n = (α*(ρ n)^2)/(r n)^2+s j n ∧
      T j n = (α*(ρ n)^2)/(r n)^2+t j n :=
    (Filter.eventually_all_finset A).2 fun j _ ↦ hClock j
  filter_upwards [hBound,hWhen] with n hn hWhen
  letI : Fact (0 < (1:ℝ)/r n) := ⟨one_div_pos.mpr (hr n)⟩
  let Ψ := physicalCoarseDilatedHeatTensorTest (r := r n) (fun j : A ↦ (c j : ℝ))
    (fun j ↦ f j) (fun j ↦ k j) (fun j ↦ (hF j).continuous.measurable) (fun j ↦ (hK j).continuous.measurable)
    (fun j ↦ (hF j).continuous.integrable_of_hasCompactSupport (hfc j))
    (fun j ↦ (hK j).continuous.integrable_of_hasCompactSupport (hkc j)) (fun j ↦ hs j n) (fun j ↦ ht j n)
  let Z := physicalMixedHeatTensorFunctional (fun j : A ↦ (c j : ℝ)*(r n)⁻¹^2)
    (fun j ↦ F₀ j n) (fun j ↦ K₀ j n) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  let Z' := physicalMixedHeatTensorFunctional (fun j : A ↦ (r n)⁻¹^2*(c j : ℝ))
    (fun j ↦ F₀ j n) (fun j ↦ K₀ j n) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  have hZ : Z = Z' := by
    dsimp only [Z,Z']
    congr 1
    funext j
    exact mul_comm _ _
  have hTransfer : mgf (centeredKernelStatistic (μ n) (Z' ∘ Vfull n)) (μ n) (θ*L n) =
      mgf (centeredKernelStatistic (ν n) (physicalFullKernelCellPairing (hΔ n) (V n) Ψ univ)) (ν n) (θ*L n) :=
    mgf_physicalRareScreenedPrefixTensor_eq_marginal (hStart n) hm (hρ n) (hr n) hα (U n) (q n) (L n) (θ*L n)
      (fun j : A ↦ (c j : ℝ)) (fun j ↦ f j) (fun j ↦ k j)
      (fun j ↦ (hF j).continuous.measurable) (fun j ↦ (hK j).continuous.measurable)
      (fun j ↦ (hF j).continuous.integrable_of_hasCompactSupport (hfc j))
      (fun j ↦ (hK j).continuous.integrable_of_hasCompactSupport (hkc j))
      (fun j ↦ s j n) (fun j ↦ t j n) (fun j ↦ S j n) (fun j ↦ T j n)
      (fun j ↦ hs j n) (fun j ↦ ht j n) (fun j ↦ hS j n) (fun j ↦ hT j n)
      (fun j ↦ (hWhen j j.2).1) (fun j ↦ (hWhen j j.2).2)
  change mgf (centeredKernelStatistic (μ n) (Z ∘ Vfull n)) (μ n) (θ*L n) ≤ _
  rw [hZ,hTransfer]
  exact hn

end FixedMass
