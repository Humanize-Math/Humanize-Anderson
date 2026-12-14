import PAM4D.TaggedProjectedMassSource
import PAM4D.TaggedStochasticTerminalDrift
import PAM4D.TaggedStochasticTerminalWard

/-!
# Actual physical end point and coefficient bounds for the projected flow
-/

open Filter Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section

namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)] {u : ℂ}
local notation "T" => PAMTorus L

theorem wilsonHeatTime_shortEnd {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (γ : ℝ) :
    wilsonHeatTime ε ρ γ (wilsonShortEnd ε ρ) = ρ^2 := by
  rw [wilsonHeatTime, if_pos le_rfl]
  have h : Real.exp (wilsonShortEnd ε ρ) = ρ/ε := Real.exp_log (div_pos hρ hε)
  rw [show (2 : ℝ) * wilsonShortEnd ε ρ = wilsonShortEnd ε ρ + wilsonShortEnd ε ρ by ring,
    Real.exp_add, h]
  field_simp [hε.ne']
  ring

theorem wilsonHeatTime_tendsto_short_right {ε ρ γ : ℝ} (hγ : 0 < γ) :
    Tendsto (wilsonHeatTime ε ρ γ) (𝓝[>] (wilsonShortEnd ε ρ)) (𝓝 (ρ^2)) := by
  let a := wilsonShortEnd ε ρ
  let f (t : ℝ) := (wilsonFullEnd ε ρ γ - t) / (2*γ)
  have hf : Continuous f := (continuous_const.sub continuous_id).div_const _
  have hfa : f a = Real.exp (-(ρ^2)/2) := by
    dsimp [f,a,wilsonFullEnd]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (by positivity : 2*γ ≠ 0)]
  have hPos : 0 < f a := hfa.symm ▸ Real.exp_pos _
  have hc : ContinuousAt (fun t => -2 * Real.log (f t)) a :=
    continuousAt_const.mul ((Real.continuousAt_log hPos.ne').comp hf.continuousAt)
  have he : -2 * Real.log (f a) = ρ^2 := by rw [hfa,Real.log_exp]; ring
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] a ≤ 𝓝 a)
  rw [he] at h
  refine h.congr' ?_
  have hev : ∀ᶠ t in 𝓝[>] a, t ∈ Ioi a := self_mem_nhdsWithin
  filter_upwards [hev] with t ht
  exact (if_neg (not_le_of_gt ht)).symm

theorem wilsonFullEnd_sub_shortEnd_le (ε ρ γ : ℝ) (hγ : 0 ≤ γ) :
    wilsonFullEnd ε ρ γ - wilsonShortEnd ε ρ ≤ 2*γ := by
  unfold wilsonFullEnd
  rw [add_sub_cancel_left]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ρ]))

/-- Normalized zero mode of the actual retained terminal resolvents. -/
def taggedProjectedCovarianceTerminal4 (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) (hm : ∀ i, 0 < (m i * u).re) (G Q : Fin 2 → ℂ[X]) (M : ℕ)
    (A : Ω → C(T, ℂ)) : TaggedL1Algebra M :=
  ((L^4 : ℝ)⁻¹) • taggedPhysicalCovarianceFourierTerminal4 (P := P) L hu huRe m hm G Q M (fun _ => 0) A

omit [IsProbabilityMeasure P] in
theorem taggedProjectedCovariance4_tendsto_terminal (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) (hm : ∀ i, 0 < (m i * u).re) (G Q : Fin 2 → ℂ[X]) (M : ℕ)
    (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖)^d) P)
    (ε ρ γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t => taggedProjectedCovariance4 (P := P) hu huRe m G Q M A (wilsonHeatTime ε ρ γ t))
      (𝓝[<] (wilsonFullEnd ε ρ γ))
      (𝓝 (taggedProjectedCovarianceTerminal4 (P := P) hu huRe m hm G Q M A)) := by
  have h := taggedPhysicalStochasticPath4_wilson_tendsto_terminal (P := P) L hu huRe id m hm (G := G) (Q := Q)
    M (fun _ : Fin 2 => taggedStochasticCharacter4 L (-(0 : Grid 4)))
    (fun _ => taggedStochasticCharacter4 L (-(0 : Grid 4)))
    (fun _ => taggedStochasticCharacter4_integrable L (-(0 : Grid 4))) (fun _ => 0) A hA hMom ε ρ γ hγ
  exact h.const_smul ((L^4 : ℝ)⁻¹)

set_option maxHeartbeats 650000 in
theorem taggedProjectedCovariance4_tendsto_short_right (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) {G Q : Fin 2 → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M : ℕ) (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖)^d) P) {ε ρ γ : ℝ}
    (hρ : 0 < ρ) (hγ : 0 < γ) :
    Tendsto (fun t => taggedProjectedCovariance4 (P := P) hu huRe m G Q M A (wilsonHeatTime ε ρ γ t))
      (𝓝[>] (wilsonShortEnd ε ρ)) (𝓝 (taggedProjectedCovariance4 (P := P) hu huRe m G Q M A (ρ^2))) := by
  obtain ⟨S,_,_,hD⟩ := taggedPhysicalStochasticPath4_hasDerivAt_split (P := P) L hu huRe id m hG hQ M
    (fun _ : Fin 2 => taggedStochasticCharacter4 L (-(0 : Grid 4)))
    (fun _ => taggedStochasticCharacter4 L (-(0 : Grid 4)))
    (fun _ => taggedStochasticCharacter4_integrable L (-(0 : Grid 4))) (fun _ => 0) A hA hMom
    (s := ρ^2) (by positivity)
  let b := taggedPhysicalCovarianceFourier4 (P := P) L hu huRe m G Q M (fun _ => 0) A
  have hb : ContinuousAt b (ρ^2) := hD.continuousAt
  exact (hb.tendsto.comp (wilsonHeatTime_tendsto_short_right (ε := ε) (ρ := ρ) hγ)).const_smul ((L^4 : ℝ)⁻¹)

theorem wilsonTailDeconvolvedWidth_pos {ε ρ γ δ t : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) (hδ : 0 < δ)
    (huRe : 0 < u.re) (hSmall : 2*δ*(Real.exp (2*γ))^2 ≤ u.re/2)
    (ht : t ∈ Ioo (wilsonShortEnd ε ρ) (wilsonFullEnd ε ρ γ)) :
    let s := wilsonHeatTime ε ρ γ t
    let r := wilsonRadius ρ γ s
    0 < (u * (s : ℂ) - (2*δ*r^2 : ℝ)).re := by
  intro s r
  have hs : ρ^2 < s := wilsonHeatTime_tail_gt hγ ht.1 ht.2
  have hR : ρ ≤ r ∧ r ≤ ρ * Real.exp (2*γ) := by
    dsimp [r,wilsonRadius]
    rw [if_neg (not_le_of_gt hs)]
    simpa only [mul_comm (Real.exp (2*γ))] using wilson_tail_radius_bounds hρ hγ.le hs.le
  have hSq : r^2 ≤ ρ^2 * (Real.exp (2*γ))^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hρ.le.trans hR.1) hR.2 2
  have hSub : 2*δ*r^2 ≤ (u.re/2)*ρ^2 := by
    calc
      _ ≤ (2*δ) * (ρ^2 * (Real.exp (2*γ))^2) := mul_le_mul_of_nonneg_left hSq (by positivity)
      _ = (2*δ*(Real.exp (2*γ))^2) * ρ^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hSmall (sq_nonneg _)
  change 0 < (u * (s : ℂ) - (2*δ*r^2 : ℝ)).re
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  nlinarith only [hSub,mul_lt_mul_of_pos_left hs huRe,mul_pos huRe (sq_pos_of_pos hρ)]

set_option maxHeartbeats 950000 in
/-- From the actual frozen-radius Wilson source, a uniform spatially
projected tail budget gives a comparison with the actual resolvent.
The short-clock corner itself is included by the proved right limit. -/
theorem taggedProjectedCovariance4_terminal_tail_rate (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) (hm : ∀ i, 0 < (m i * u).re) {G Q : Fin 2 → ℂ[X]}
    (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i)) (M : ℕ)
    (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖)^d) P)
    {ε ρ γ δ budget : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hδ : 0 < δ)
    (hSmall : 2*δ*(Real.exp (2*γ))^2 ≤ u.re/2) (hBudget : 0 ≤ budget)
    (hSource : ∀ t ∈ Ioo (wilsonShortEnd ε ρ) (wilsonFullEnd ε ρ γ),
      let s := wilsonHeatTime ε ρ γ t
      ∀ hτ : 0 < δ * wilsonRadius ρ γ s ^ 2,
        ‖taggedProjectedCovarianceSource4 (P := P) hu huRe m G Q M hτ ρ γ δ s A‖ ≤ budget) :
    ‖taggedProjectedCovarianceTerminal4 (P := P) hu huRe m hm G Q M A -
      taggedProjectedCovariance4 (P := P) hu huRe m G Q M A (ρ^2)‖ ≤ budget * (2*γ) := by
  let a := wilsonShortEnd ε ρ
  let b := wilsonFullEnd ε ρ γ
  let w (s : ℝ) := taggedProjectedCovariance4 (P := P) hu huRe m G Q M A s
  let f (t : ℝ) := w (wilsonHeatTime ε ρ γ t)
  let e := taggedProjectedCovarianceTerminal4 (P := P) hu huRe m hm G Q M A
  have hab : a < b := by dsimp [a,b,wilsonFullEnd]; exact lt_add_of_pos_right _ (by positivity)
  have hR (t : ℝ) (ht : t < b) : 0 < δ * wilsonRadius ρ γ (wilsonHeatTime ε ρ γ t)^2 := by
    rw [wilsonRadius_heatTime hε hρ hγ ht]
    positivity
  let D (t : ℝ) := if ht : t < b then taggedProjectedCovarianceSource4 (P := P)
    hu huRe m G Q M (hR t ht) ρ γ δ (wilsonHeatTime ε ρ γ t) A else 0
  have hD (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt f (D t) t := by
    have hθ := wilsonTailDeconvolvedWidth_pos hρ hγ hδ huRe hSmall ht
    have h := taggedProjectedCovariance4_hasDerivAt_frozen_source (P := P) hu huRe m hG hQ M A hA hMom
      hε hρ hγ hδ ht.2 ht.1.ne' hθ
    dsimp only [D]
    rw [dif_pos ht.2]
    exact h
  have hB (t : ℝ) (ht : t ∈ Ioo a b) : ‖D t‖ ≤ budget := by
    dsimp only [D]
    rw [dif_pos ht.2]
    exact hSource t ht (hR t ht.2)
  have hEnd : Tendsto f (𝓝[<] b) (𝓝 e) :=
    taggedProjectedCovariance4_tendsto_terminal hu huRe m hm G Q M A hA hMom ε ρ γ hγ
  have hLocal (start : ℝ) (hs : start ∈ Ioo a b) : ‖e - f start‖ ≤ budget * (2*γ) := by
    have hIncl {t : ℝ} (ht : t ∈ Ico start b) : t ∈ Ioo a b := ⟨hs.1.trans_le ht.1,ht.2⟩
    refine (terminalLeft_norm_sub_le hs.2 hBudget f D e (fun t ht => hD t (hIncl ht))
      (fun t ht => hB t (hIncl ht)) hEnd).trans ?_
    exact mul_le_mul_of_nonneg_left ((sub_le_sub_left hs.1.le b).trans
      (wilsonFullEnd_sub_shortEnd_le ε ρ γ hγ.le)) hBudget
  have hAt : Tendsto f (𝓝[>] a) (𝓝 (w (ρ^2))) :=
    taggedProjectedCovariance4_tendsto_short_right hu huRe m hG hQ M A hA hMom (ε := ε) hρ hγ
  apply isClosed_Iic.mem_of_tendsto ((tendsto_const_nhds.sub hAt).norm)
  have hAfter : ∀ᶠ t in 𝓝[>] a, a < t := self_mem_nhdsWithin
  have hBefore : ∀ᶠ t in 𝓝[>] a, t < b := nhdsWithin_le_nhds (Iio_mem_nhds hab)
  filter_upwards [hAfter,hBefore] with t ht htb
  exact hLocal t ⟨ht,htb⟩

theorem taggedL1CoefficientCLM_norm_le {M : ℕ} (d : ↥(covarianceDegrees M)) (a : TaggedL1Algebra M) :
    ‖taggedL1CoefficientCLM M d a‖ ≤ ‖a‖ := by
  obtain ⟨p,rfl⟩ := taggedL1Mk_surjective M a
  rw [taggedL1CoefficientCLM_mk, norm_taggedL1Mk]
  exact taggedCovarianceCoeff_norm_le (mem_covarianceDegrees.mp d.2) p

theorem taggedL1CoefficientCLM_sub_le {M : ℕ} (d : ↥(covarianceDegrees M)) (a b : TaggedL1Algebra M) :
    ‖taggedL1CoefficientCLM M d a - taggedL1CoefficientCLM M d b‖ ≤ ‖a-b‖ := by
  rw [← map_sub]
  exact taggedL1CoefficientCLM_norm_le d _

/-- A comparison in the coefficient norm controls every individual
coefficient as well as the entire high-odd Ward observable with the
same error. -/
theorem taggedTerminalObservableRates4 {M : ℕ} (actual head reference : TaggedL1Algebra M)
    {E C : ℝ} (hHead : ‖head-reference‖ ≤ E) (hTail : ‖actual-head‖ ≤ C) :
    (∀ d : ↥(covarianceDegrees M), ‖taggedL1CoefficientCLM M d actual -
        taggedL1CoefficientCLM M d reference‖ ≤ E+C) ∧
      ∀ N : ℕ, ∀ hCut : 2*N+2 ≤ M, ‖taggedL1WardSelectionCLM M N hCut actual -
        taggedL1WardSelectionCLM M N hCut reference‖ ≤ E+C := by
  have h : ‖actual-reference‖ ≤ E+C := by
    have he : actual-reference = (actual-head)+(head-reference) := by abel
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add hTail hHead).trans_eq (add_comm _ _))
  exact ⟨fun d => (taggedL1CoefficientCLM_sub_le d actual reference).trans h,
    fun _ hCut => (taggedL1WardSelectionCLM_sub_le hCut actual reference).trans h⟩

omit [IsProbabilityMeasure P] in
/-- Reinstating the one Haar volume converts the normalized Ward
observable directly into the selected sum of actual resolvent moments. -/
theorem taggedProjectedCovarianceTerminal4_wardSelection_zero (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) (hm : ∀ i, 0 < (m i * u).re) (G Q : Fin 2 → ℂ[X]) {M N : ℕ}
    (hCut : 2*N+2 ≤ M) (A : Ω → C(T, ℂ)) :
    let W (i : Fin 2) (ω : Ω) := finiteVertex (M + 1) (uvBoundedPotential (A ω) (G i) (Q i))
      (C (angledConvolutionResolvent4 L hu huRe (m i) (hm i)))
    taggedL1WardSelectionCLM M N hCut (taggedProjectedCovarianceTerminal4 (P := P) hu huRe m hm G Q M A) =
      ((L^4 : ℝ)⁻¹) • ∑ q : Fin (N+1), uvOrderedCumulant P (fun i ω =>
        ∫ y, ((W i ω).coeff (taggedTwoSlotDegreeTuple (taggedWardBidegree hCut q) i : ℕ) (1 : C(T,ℂ))) y) := by
  intro W
  unfold taggedProjectedCovarianceTerminal4
  change ((taggedL1WardSelectionCLM M N hCut).restrictScalars ℝ) (((L^4 : ℝ)⁻¹) • _) = _
  rw [map_smul]
  change ((L^4 : ℝ)⁻¹) • taggedL1WardSelectionCLM M N hCut
    (taggedPhysicalCovarianceFourierTerminal4 (P := P) L hu huRe m hm G Q M (fun _ => 0) A) = _
  rw [taggedPhysicalCovarianceFourierTerminal4_wardSelection_zero]

end PAM4D
