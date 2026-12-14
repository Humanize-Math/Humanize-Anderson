import FixedMass.PhysicalRareRawProfile
import FixedMass.PhysicalRareScreenedPrefixProfile
import FixedMass.RareWeightedPhysicalProbes
import FixedMass.RareLinearObservationClocks

/-! The two lower endpoints have the same countably indexed diagonal
tests, with the appropriate variance of the field at the start. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace RareRayleighScales

def weightedLinearDiagonal (d : RareRayleighScales) (p : RareWeightedProbeFamily)
    {α : ℝ} (hα : 0 < α) (j : ℕ) : EuclideanRealL2 :=
  rareLinearDiagonal (d.linearTimeLimit_pos hα j) (d.linearTimeLimit α j) (p.leftLp j) (p.rightLp j)

def coarseLeft (d : RareRayleighScales) (p : RareWeightedProbeFamily) {α : ℝ} (hα : 0 < α)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (j n : ℕ) : C(UnitTorus, ℝ) :=
  letI : Fact (0 < (1:ℝ)/r n) := ⟨one_div_pos.mpr (hr n)⟩
  unitCoarseDilatedHeatProfile (r := r n) (d.linearTime_pos hα j n) (p.left j) (p.left j).continuous.measurable
    ((p.left j).continuous.integrable_of_hasCompactSupport (p.compact_left j))

def coarseRight (d : RareRayleighScales) (p : RareWeightedProbeFamily) {α : ℝ} (hα : 0 < α)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (j n : ℕ) : C(UnitTorus, ℝ) :=
  letI : Fact (0 < (1:ℝ)/r n) := ⟨one_div_pos.mpr (hr n)⟩
  unitCoarseDilatedHeatProfile (r := r n) (d.linearTime_pos hα j n) (p.right j) (p.right j).continuous.measurable
    ((p.right j).continuous.integrable_of_hasCompactSupport (p.compact_right j))

end RareRayleighScales

set_option maxHeartbeats 3200000 in
theorem physicalRareRaw_indexed_profile_inputs
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (d : RareRayleighScales) (p : RareWeightedProbeFamily) {α : ℝ} (hα : 0 < α)
    (r ε : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hPeriod : Tendsto (fun n ↦ 1/r n) atTop atTop)
    (hε : ∀ n, 0 < ε n) (hε₁ : ∀ᶠ n in atTop, ε n < 1)
    (N : ℕ → ℕ) (Q : ∀ n, Fin (N n) → ScreeningRadius)
    {strength v₀ : ℝ} (hVariance : strength^2 ≤ v₀) :
    let L (n : ℕ) := logCutoff (ε n)
    let μ (n : ℕ) := physicalScreeningProductLaw P (L n) (Q n)
    let F (i n : ℕ) := d.coarseLeft p hα r hr i n
    let K (i n : ℕ) := d.coarseRight p hα r hr i n
    let X (n : ℕ) (ω : Ω × (Fin (N n) → UnitTorusCandidate)) (i : ℕ) :=
      microscopicGaussianPairing φ W (ε n) (coupling strength (ε n)) ((r n)⁻¹^2 • (F i n*K i n)) ω.1
    let D (i : ℕ) := d.weightedLinearDiagonal p hα i
    (∀ (A : Finset ℕ) (c : A → ℚ) n θ,
      Integrable (fun ω ↦ Real.exp ((θ*L n)*∑ j : A,(c j : ℝ)*X n ω j)) (μ n)) ∧
    (∀ (A : Finset ℕ) (c : A → ℚ) (θ η : ℝ), 0 < η → ∀ᶠ n in atTop,
      mgf (fun ω ↦ ∑ j : A,(c j : ℝ)*X n ω j) (μ n) (θ*L n) ≤
        Real.exp ((θ^2*(v₀*‖∑ j : A,(c j : ℝ) • D j‖^2)/2+η)*L n)) := by
  intro L μ F K X D
  have hWindow := exists_rareLinearTest_finite_window (fun j ↦ p.left j) (fun j ↦ p.right j)
    p.compact_left p.compact_right (d.linearTime α) (d.linearTime α)
    (d.linearTimeLimit α) (d.linearTimeLimit α) (d.linearTimeLimit_pos hα) (d.linearTimeLimit_pos hα)
    (d.tendsto_linearTime α) (d.tendsto_linearTime α)
  exact physicalRareRaw_rational_profile_inputs φ W r ε hr hPeriod hε hε₁ N Q strength
    (fun j ↦ p.left j) (fun j ↦ p.right j) (fun j ↦ (p.left j).continuous.measurable)
    (fun j ↦ (p.right j).continuous.measurable)
    (fun j ↦ (p.left j).continuous.integrable_of_hasCompactSupport (p.compact_left j))
    (fun j ↦ (p.right j).continuous.integrable_of_hasCompactSupport (p.compact_right j))
    (d.linearTime α) (d.linearTime α) (d.linearTimeLimit α) (d.linearTimeLimit α)
    (d.linearTime_pos hα) (d.linearTime_pos hα) (d.linearTimeLimit_pos hα) (d.linearTimeLimit_pos hα)
    (d.tendsto_linearTime α) (d.tendsto_linearTime α) hWindow p.leftLp p.rightLp p.coe_leftLp p.coe_rightLp
    hVariance

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 3500 in
theorem physicalRareScreened_indexed_profile_inputs
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c₀ strength H : ℝ} {k₀ : ℕ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hc₀ : 0 < c₀) (hstrength : 0 < strength)
    (hH : 0 ≤ H) (hk₀ : 1 ≤ k₀)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (d : RareRayleighScales) (p : RareWeightedProbeFamily)
    (L r ε B C : ℕ → ℝ) (hL₀ : ∀ n, 0 < L n) (hL : Tendsto L atTop atTop)
    (hr : ∀ n, 0 < r n) (hPeriod : Tendsto (fun n ↦ 1/r n) atTop atTop) (hB : ∀ n, 0 ≤ B n)
    (hScales : ∀ᶠ n in atTop, r n ≤ 1 ∧ 0 < ε n)
    (N start : ℕ → ℕ) (hStart : ∀ n, start n ≤ N n) (q : ∀ n, Fin (N n) → ScreeningRadius)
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
    let Y (n : ℕ) w := kernelPair (V n w) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
    let F₀ (j n : ℕ) := d.coarseLeft p hα r hr j n
    let K₀ (j n : ℕ) := d.coarseRight p hα r hr j n
    let Vfull (n : ℕ) := effectivePotential (cutoffGreen m ((ρ n)^2) hm (pow_pos (hρ n) 2)) ∘ (Pfull n).operator
    let X (n : ℕ) ω (j : ℕ) := (r n)⁻¹^2*centeredKernelStatistic (μ n)
      (physicalRareScreenedTensorPair 0 0 le_rfl le_rfl (F₀ j n) (K₀ j n) ∘ Vfull n) ω
    let D (j : ℕ) := d.weightedLinearDiagonal p hα j
    (∀ᶠ n in atTop, screeningScheduleInputReach (q' n)+ε n*φ.radius ≤ H*ρ n) →
    (∀ n, ∀ᵐ w ∂(μ n), physicalScreeningGapAt m hm (hρ n) δ ((Pfull n).operator w)) →
    (∀ᶠ n in atTop, ∀ᵐ w ∂(ν n), physicalScreeningGapAt m hm (hρ n) δ ((Pstart n).operator w)) →
    (∀ᶠ n in atTop, ∀ x : UnitTorus,
      (ν n) (physicalRoughKernelGood (hΔ n) (ρ n) (roughThreshold strength (L n) k₀) (V n) x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c₀*(L n)*(roughThreshold strength (L n) k₀)^2)))) →
    Tendsto (fun n ↦ (L n : ℂ)*physicalTestedCovariance (ν n) (Y n) (Y n)) atTop (𝓝 (v₀ : ℂ)) →
    (∀ (A : Finset ℕ) (c : A → ℚ) n θ,
      Integrable (fun ω ↦ Real.exp ((θ*L n)*∑ j : A,(c j : ℝ)*X n ω j)) (μ n)) ∧
    (∀ (A : Finset ℕ) (c : A → ℚ) (θ η : ℝ), 0 < η → ∀ᶠ n in atTop,
      mgf (fun ω ↦ ∑ j : A,(c j : ℝ)*X n ω j) (μ n) (θ*L n) ≤
        Real.exp ((θ^2*(v₀*‖∑ j : A,(c j : ℝ) • D j‖^2)/2+η)*L n)) := by
  intro ρ hρ q' μ ν U Pfull Pstart V hΔ Y F₀ K₀ Vfull X D hReach hGapfull hGap hRough hCov
  let Δ (n : ℕ) := (α*(ρ n)^2)/(r n)^2
  have hDelta : Tendsto Δ atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0:ℝ) < 20 by norm_num)).comp hL
    have h' := (h.pow 2).const_mul α
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at h'
    refine h'.congr fun n ↦ ?_
    dsimp only [Function.comp_apply,Δ,ρ]
    field_simp [(hr n).ne']
    <;> ring
  have hR (j : ℕ) := exists_rare_screened_residual_heat_clock (d.linearTime α j) Δ
    (d.linearTimeLimit_pos hα j) (d.linearTime_pos hα j) (d.tendsto_linearTime α j) hDelta
  choose s hs hSL hWhen using hR
  choose F hF using p.lipschitz_left
  choose K hK using p.lipschitz_right
  exact physicalRareScreenedPrefix_rational_profile_inputs hm hδ hα hc₀ hstrength hH hk₀ φ W L r ε B C
    hL₀ hL hr hPeriod hB hScales N start hStart q (fun j ↦ p.left j) (fun j ↦ p.right j) F K hF hK
    p.compact_left p.compact_right s s (d.linearTime α) (d.linearTime α) (d.linearTimeLimit α) (d.linearTimeLimit α)
    hs hs (d.linearTime_pos hα) (d.linearTime_pos hα) (d.linearTimeLimit_pos hα) (d.linearTimeLimit_pos hα) hSL hSL
    p.leftLp p.rightLp p.coe_leftLp p.coe_rightLp hVariance
    (fun j ↦ (hWhen j).mono fun _ hj ↦ ⟨hj.symm,hj.symm⟩) hReach hGapfull hGap hRough hCov

end FixedMass

