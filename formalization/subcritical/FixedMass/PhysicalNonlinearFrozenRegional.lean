import FixedMass.PhysicalNonlinearFrozenMoments
import FixedMass.PhysicalNonlinearCellLocality
import FixedMass.RegionalProductTimePullback

/-! Conditional averaging of an exact logarithmic flow interval with
fixed screening and a common retained spatial input region. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def frozenNonlinearTimeCell {Ω : Type*} [MeasurableSpace Ω] {m r₀ α : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (U : ScreeningPotentialSection Ω)
    (ψ : ℝ → C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) (c : ℝ)
    (p : Ω × ℝ) : ℝ :=
  physicalFrozenNonlinearPairing hm hr₀ hα U.operator (fun p ↦ ψ p.1 p.2) S p.2 p.1/c

private theorem measurable_frozenNonlinearTimeCell {Ω : Type*} [MeasurableSpace Ω] {m r₀ α : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (U : ScreeningPotentialSection Ω)
    (ψ : ℝ → C(UnitTorus × UnitTorus, ℝ))
    (hψ : Measurable (fun p : ℝ × (UnitTorus × UnitTorus) ↦ ψ p.1 p.2)) (S : Set UnitTorus) (c : ℝ) :
    Measurable (frozenNonlinearTimeCell hm hr₀ hα U ψ S c) :=
  ((measurable_physicalFrozenNonlinearPairing hm hr₀ hα U.bound_nonneg U.operator U.operator_norm_le
    U.operator_measurable _ hψ S).comp measurable_swap).div_const c

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

def regionalPhysicalFrozenNonlinearIntervalAverage (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B ε α r₀ : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hα : 0 < α) (hr₀ : 0 < r₀)
    (strength C₀ L : ℝ) (q : Fin n → ScreeningRadius)
    (E : Set UnitTorus) [Nonempty E] (A : Set UnitTorus) (hA : MeasurableSet A)
    (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i))
    (ψ : ℝ → C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) (c a b : ℝ) : ScreeningRegionalInput n → ℝ :=
  let μ := physicalScreeningProductLaw P L q
  let O := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ)
  let U := physicalRegionalScreeningReconstruction m hm hB strength ε C₀ q C hC
  let F := frozenNonlinearTimeCell hm hr₀ hα U ψ S c
  regionalProductAverage (μ.map O) (fun p ↦ ∫ s in Ioc a b, F (p,s))

theorem measurable_regionalPhysicalFrozenNonlinearIntervalAverage (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B ε α r₀ : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hα : 0 < α) (hr₀ : 0 < r₀)
    (strength C₀ L : ℝ) (q : Fin n → ScreeningRadius)
    (E : Set UnitTorus) [Nonempty E] (A : Set UnitTorus) (hA : MeasurableSet A)
    (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i))
    (ψ : ℝ → C(UnitTorus × UnitTorus, ℝ))
    (hψ : Measurable (fun p : ℝ × (UnitTorus × UnitTorus) ↦ ψ p.1 p.2))
    (S : Set UnitTorus) (c a b : ℝ) :
    Measurable (regionalPhysicalFrozenNonlinearIntervalAverage φ W hm hB hε hα hr₀ strength C₀ L q E A hA C hC ψ S c a b) := by
  let μ := physicalScreeningProductLaw P L q
  let O := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ)
  have hO : Measurable O := measurable_screeningRegionalInput φ W hε E Aᶜ hA.compl _ (fun i ↦ (hC i).compl)
  letI : IsProbabilityMeasure (μ.map O) := isProbabilityMeasure_map hO.aemeasurable
  let U := physicalRegionalScreeningReconstruction m hm hB strength ε C₀ q C hC
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  have hF := measurable_frozenNonlinearTimeCell hm hr₀ hα U ψ hψ S c
  exact measurable_regionalProductAverage (ν := μ.map O) _
    (hF.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_regionalPhysicalFrozenNonlinearIntervalAverage_error_and_moments {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1) :
    ∃ B₀ γ : ℝ, 0 ≤ B₀ ∧ 0 < γ ∧ ∀ {n : ℕ} (φ : UnitTorusMollifier)
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {B ε r₀ ρmax R M a b : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hr₀ : 0 < r₀),
      0 < ρmax → a ≤ b → ρmax ≤ R/(32*Real.pi) →
      (∀ s ∈ Ioc a b, let ρ := r₀*Real.exp s;
        ρ ≤ ρmax ∧ ρ ≤ 1/2 ∧ 2*Real.pi*ρ ≤ 1 ∧ 4*(α*ρ^2) ≤ 1) →
      ∀ (strength C₀ L : ℝ) (q : Fin n → ScreeningRadius) (z : UnitTorus),
      R+screeningScheduleInputReach q ≤ M →
      ∀ [Nonempty (Metric.closedBall z M)] (A : Set UnitTorus) (hA : MeasurableSet A),
      Metric.closedBall z (M+ε*φ.radius) ⊆ A →
      ∀ (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i)),
      (∀ i, Metric.closedBall z (R+screeningScheduleCentreReach q i) ⊆ C i) →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB strength ε C₀ (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ s ∈ Ioc a b, ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos s)) δ (U.operator p)) →
      ∀ (ψ : ℝ → C(UnitTorus × UnitTorus, ℝ)),
      Measurable (fun p : ℝ × (UnitTorus × UnitTorus) ↦ ψ p.1 p.2) →
      ∀ (S : Set UnitTorus), MeasurableSet S →
      (∀ s ∈ Ioc a b, S ⊆ Metric.closedBall z ((r₀*Real.exp s)/2)) →
      ∀ {w c : ℝ}, 0 ≤ w → 0 < c → (∀ s ∈ Ioc a b, ∀ x ∈ S, ∀ y, ‖ψ s (x,y)‖ ≤ w) →
      let ν := (volume : Measure ℝ).restrict (Ioc a b)
      let I := screeningRegionalInput φ W hε (Metric.closedBall z M) A hA C
      let Z := regionalPhysicalFrozenNonlinearIntervalAverage φ W hm hB hε hα hr₀ strength C₀ L q
        (Metric.closedBall z M) A hA C hC ψ S c a b ∘ I
      let F := frozenNonlinearTimeCell hm hr₀ hα U ψ S c
      let G (p : Ω × (Fin n → UnitTorusCandidate)) := ∫ s, F (p,s) ∂ν
      Integrable F (μ.prod ν) →
      Measurable Z ∧ (∫ p, Z p ∂μ) = (∫ p, G p ∂μ) ∧
      (∀ᵐ p ∂μ, |G p-Z p| ≤ (b-a)*w*B₀*ρmax^2*Real.exp (-(γ*(R/ρmax)))/c) ∧
      ∀ k : ℕ, Integrable (fun p ↦ |G p|^k) μ →
        Integrable (fun p ↦ |Z p|^k) μ ∧ (∫ p, |Z p|^k ∂μ) ≤ ∫ p, |G p|^k ∂μ := by
  obtain ⟨B₀,γ,hB₀,hγ,hLocal⟩ := exists_physicalNonlinearFlowCellPairing_locality hm hδ hα hα'
  refine ⟨B₀,γ,hB₀,hγ,?_⟩
  intro n φ W B ε r₀ ρmax R M a b hB hε hr₀ hρmax hab hRadius hGeom strength C₀ L q z hReach
    _ A hA hGauss C hC hMark μ U hGap ψ hψm S hS hSball w c hw hc hψ ν I Z F G hFin
  let E := Metric.closedBall z M
  let O := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ)
  have hI : Measurable I := measurable_screeningRegionalInput φ W hε E A hA C hC
  have hO : Measurable O := measurable_screeningRegionalInput φ W hε E Aᶜ hA.compl _ (fun i ↦ (hC i).compl)
  let μ₀ := μ.map I
  let μ₁ := μ.map O
  letI : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map hI.aemeasurable
  letI : IsProbabilityMeasure μ₁ := isProbabilityMeasure_map hO.aemeasurable
  letI : IsFiniteMeasure ν := ⟨by
    change (volume : Measure ℝ).restrict (Ioc a b) univ < ⊤
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hInd : IndepFun I O μ := indepFun_screeningRegionalInput_compl φ W hε E A hA L q C hC
  let U' := physicalRegionalScreeningReconstruction m hm hB strength ε C₀ q C hC
  let F' := frozenNonlinearTimeCell hm hr₀ hα U' ψ S c
  have hF' : Measurable F' := measurable_frozenNonlinearTimeCell hm hr₀ hα U' ψ hψm S c
  have hEq : ∀ᵐ p ∂μ, ∀ s : ℝ, F (p,s) = F' ((I p,O p),s) := by
    filter_upwards [physicalScreening_operator_eq_reconstruction
      φ W m hm hB hε strength C₀ L q E A hA C hC] with p hp
    intro s
    change U.operator p = U'.operator (I p,O p) at hp
    simp only [F,F',frozenNonlinearTimeCell,physicalFrozenNonlinearPairing,ordinaryEffectivePath,hp]
  have hAgree : ∀ᵐ x ∂μ₀, ∀ᵐ y ∂μ₁, ∀ᵐ y' ∂μ₁, ∀ v ∈ Metric.closedBall z R,
      U'.value ((x,y'),v) = U'.value ((x,y),v) :=
    physicalRegionalScreeningReconstruction_eq_on_ball φ W m hm hB hε strength C₀ L q z hReach A hA hGauss C hC hMark
  let d := w*B₀*ρmax^2*Real.exp (-(γ*(R/ρmax)))/c
  have hR₀ : 0 ≤ R := by
    have h := (le_div_iff₀ (by positivity : 0 < 32*Real.pi)).1 (hρmax.le.trans hRadius)
    simpa only [zero_mul] using h
  have hOsc : ∀ᵐ s ∂ν, ∀ᵐ x ∂μ₀, ∀ᵐ y ∂μ₁, ∀ᵐ y' ∂μ₁,
      |F' ((x,y),s)-F' ((x,y'),s)| ≤ d := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
    let ρ := r₀*Real.exp s
    have hρ : 0 < ρ := mul_pos hr₀ (Real.exp_pos s)
    letI : Fact (0 < (1 : ℝ)/ρ) := ⟨one_div_pos.mpr hρ⟩
    obtain ⟨hρup,hρhalf,hπ,hTime⟩ := hGeom s hs
    have hGap' : ∀ᵐ p ∂μ₀.prod μ₁, physicalScreeningGapAt m hm hρ δ (U'.operator p) :=
      physicalRegionalScreeningReconstruction_ae_gap φ W hm hρ hB hε strength C₀ L q E A hA C hC (hGap s hs)
    have hSVolume : (volume : Measure UnitTorus).real S ≤ ρ^4 := by
      have h := unitTorus_measureReal_closedBall_le z (show 0 ≤ ρ/2 by positivity)
      exact (measureReal_mono (hSball s hs)).trans (by simpa only [show 2*(ρ/2)=ρ by ring] using h)
    filter_upwards [hAgree,Measure.ae_ae_of_ae_prod hGap'] with x hx hGapx
    filter_upwards [hx,hGapx] with y hy hGapy
    filter_upwards [hy,hGapx] with y' hy' hGapy'
    have hV := ordinaryEffectivePath_eq_at_logRadius hm hr₀ U'.operator s
    dsimp only [F',frozenNonlinearTimeCell,physicalFrozenNonlinearPairing]
    rw [← sub_div,abs_div,abs_of_pos hc,hV]
    let ht := mul_pos hα (sq_pos_of_pos hρ)
    let V := fun p ↦ effectivePotential (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U'.operator p)
    have h := hLocal hρ hρhalf hπ hTime (hρup.trans hRadius) z S hS (hSball s hs) hSVolume
      U' U' (x,y) (x,y') hGapy hGapy' (ae_of_all _ hy') (ψ s) hw (hψ s hs)
    change |physicalNonlinearFlowCellPairing ht m ρ α V (ψ s) S (x,y) -
      physicalNonlinearFlowCellPairing ht m ρ α V (ψ s) S (x,y')|/c ≤ _
    have hExp : Real.exp (-(γ*(R/ρ))) ≤ Real.exp (-(γ*(R/ρmax))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hR₀ hρ hρup) hγ.le))
    refine (div_le_div_of_nonneg_right h hc.le).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hρ.le hρup 2) (mul_nonneg hw hB₀))
      (by simpa only [neg_mul] using hExp) (Real.exp_nonneg _) (by positivity)) hc.le
  obtain ⟨hMeas,hMean,hErr,hPM⟩ := regionalProductTimeAverage_pullback_error_and_moments hI hO hInd F F' hF' hEq hFin hOsc
  have hν : ν.real univ = b-a := by
    simp only [ν,Measure.real_def,Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  refine ⟨hMeas,hMean,hErr.mono (fun p hp ↦ hp.trans_eq ?_),hPM⟩
  rw [hν]
  dsimp only [d]
  ring

end FixedMass
