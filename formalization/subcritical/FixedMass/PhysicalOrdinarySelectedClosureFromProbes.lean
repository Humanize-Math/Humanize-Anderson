import FixedMass.PhysicalOrdinarySelectedClosure
import FixedMass.RareOrdinarySelectedStrongPotential
import FixedMass.RareSelectedWeightedReadout
import FixedMass.RareRayleighEarlierRadius

/-! The retained countable Gaussian and error tests supply the full
weighted approximation on the selected physical path. -/

open Filter Function MeasureTheory PAM4D Metric Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

namespace RareRayleighScales

def physicalOrdinaryWeightedKernelReadout (d : RareRayleighScales)
    {m α : ℝ} (hm : 0 < m) (hα : 0 ≤ α) (D : RareWeightedProbeFamily)
    (U : ℕ → UnitTorusOperator) (i : RareWeightedTestIndex) (n : ℕ) : ℝ :=
  ⟪@rareCenteredRealize (d.L n) (d.hL₀ n)
      (@rareScaledSmoothedPotential (d.L n) m α (d.τ i.1 n) (d.hL₀ n) hm hα (d.hτ₀ i.1 n) (U i.1))
        (D.asLp i.2.1 i.2.2.2.1),D.asLp i.2.2.1 i.2.2.2.2⟫_ℝ

end RareRayleighScales

set_option maxHeartbeats 6200000 in
set_option maxRecDepth 3500 in
theorem exists_physicalOrdinary_selectedSchedule_contradiction_of_probes
    {m δ α M : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α < 1) (hM : 0 ≤ M) :
    ∃ B > 0, ∀ {Ω : Type*} [MeasurableSpace Ω]
      (d : RareRayleighScales)
      {S : ℕ → ℕ} (U₀ : ℕ → ScreeningPotentialSection Ω) (q : ∀ n, Fin (S n) → ScreeningRadius)
      (cut : ℕ → ℕ → ℕ) (hcut : ∀ j n, cut j n ≤ S n)
      (step : ℕ → ∀ n, Fin (S n)) (ω : ∀ n, Ω × (Fin (S n) → UnitTorusCandidate))
      (R R₂ : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
      (N : ℕ → ℕ → ℕ) (hN : ∀ j n, 0 < N j n)
      (hTalenti : TalentiSharpSobolev4) (h : EuclideanRealL2)
      {κ z c v C : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hz : 0 < z) (hz₁ : z ≤ 1)
      (hc : 0 ≤ c) (hv : 0 ≤ v) (hC : 0 ≤ C)
      {P₀ Q₀ p G : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 ≤ Q₀) (hp : 0 < p) (hp₁ : p < 1) (hG : 1 ≤ G)
      (hLower : ∀ j, P₀*p^j ≤ d.η j) (hUpper : ∀ j, d.η j ≤ Q₀*p^j)
      (hMono : ∀ j, d.η (j+1) ≤ d.η j) (hRatio : ∀ j, α*(d.η j)^2 ≤ (d.η (j+1))^2)
      (hEarlier : ∀ j, d.η j ≤ G*d.η (j+1))
      (a : ℕ → ℝ) (ha : ∀ j, 0<a j)
      (D : RareWeightedProbeFamily)
      (X : ∀ n, (Ω × (Fin (S n) → UnitTorusCandidate)) → ℕ → ℝ)
      (Eerr : RareWeightedTestIndex → ℕ → ℝ) (pErr : ℕ)
      {Cerr barη : ℝ} (hCerr : 0 ≤ Cerr) (hbarη : 0 < barη)
      (hEerr : ∀ i, d.η i.1 < barη → Tendsto (Eerr i) atTop (𝓝 0)),
      let r (n : ℕ) := (d.L n)⁻¹
      let hr (n : ℕ) := inv_pos.mpr (d.hL₀ n).out
      let l (j n : ℕ) := Real.sqrt (d.τ j n)
      let hl (j n : ℕ) := Real.sqrt_pos.2 (d.hτ₀ j n)
      let U (j n : ℕ) := physicalScreeningOnSchedulePrefix m hm (U₀ n) (q n) (hcut j n)
      let W (j n : ℕ) := (U j n).operator (ω n)
      let V (n : ℕ) := effectivePotential (cutoffGreen m ((r n)^2) hm (pow_pos (hr n) 2)) (W 0 n)
      let I (j n : ℕ) := d.centeredInverse hm W j n
      let qStep (j n : ℕ) := q n ∘ Fin.castLE (step j n).isLt
      let Tₙ (j n : ℕ) := @rareCenteredRealize (d.L n) (d.hL₀ n)
        (@rareScaledSmoothedPotential (d.L n) m α (d.τ j n) (d.hL₀ n) hm hα.le (d.hτ₀ j n) (W j n))
      let t (j : ℕ) := α*(d.η j)^2
      let ht (j : ℕ) : 0 < t j := mul_pos hα (sq_pos_of_pos (d.hη₀ j))
      let f (i : ℕ) := rareLinearDiagonal (ht (rareWeightedProbeIndex i).1) (t (rareWeightedProbeIndex i).1)
        (D.leftLp i) (D.rightLp i)
      let Y (i : RareWeightedTestIndex) (n : ℕ) (w : Ω × (Fin (S n) → UnitTorusCandidate)) :=
        d.physicalOrdinaryWeightedKernelReadout hm hα.le D (fun j ↦ (U j n).operator w) i n
      let Bad (i : RareWeightedTestIndex) (n : ℕ) :=
        if d.η i.1 < barη then
          {w | Cerr*(l i.1 n/r n)^2*(1+|Real.log (l i.1 n/r n)|)^pErr*
            (rareWeightedProbeNorm (D.test i.2.1 i.2.2.2.1)*rareWeightedProbeNorm (D.test i.2.2.1 i.2.2.2.2))
            +Eerr i n < ‖Y i n w-X n w (Encodable.encode i)‖}
        else ∅
      (∀ n, d.τ 0 n = (r n)^2) →
      (∀ j n, cut j n ≤ cut 0 n) →
      (∀ j, ∀ᶠ n in atTop, cut j n = (step j n).val+1 ∧ cut (j+1) n = (step j n).val) →
      (∀ j, Tendsto (fun n ↦ (q n (step j n)).radius/r n) atTop (𝓝 (a j))) →
      (∀ j n, physicalScreeningGapAt m hm (hl j n) δ (W j n)) →
      (∀ j f g, Tendsto (fun n ↦ ⟪f,I j n g⟫_ℝ) atTop (𝓝 ⟪f,R j g⟫_ℝ)) →
      (∀ j f g, Tendsto (fun n ↦ ⟪f,(I j n*I j n) g⟫_ℝ) atTop (𝓝 ⟪f,R₂ j g⟫_ℝ)) →
      (∀ j n, 1/(N j n:ℝ) ≤ l j n) →
      (∀ j M', 1 ≤ M' → ∀ᶠ n in atTop,
        (∑ i ∈ physicalRoughWindowCells (N j n) 0 (r n) (l j n) M',
          (physicalScreeningRoughCell hm hα (hl j n) (U j n) (unitCoarseGridCentre (N j n) i) (ω n))^2)
            ≤ C*(physicalRoughPolyLog (d.η j) M')^4) →
      (∀ j M' : ℕ, ∀ᶠ n in atTop, ∀ x ∈ closedBall (0:UnitTorus) ((M':ℝ)*r n),
        physicalScreeningLastJump m hm (U₀ n) (qStep j n) (screeningPrefixView (step j n).isLt (ω n)) x = 0) →
      (∀ i,Tendsto (fun n ↦ X n (ω n) i) atTop (𝓝 ⟪f i,h⟫_ℝ)) →
      (∀ k, ∀ᶠ n in atTop, ω n ∉ rareWeightedExclusions Bad k n) →
      ‖h‖ ≤ Real.sqrt (2*(c*z^2)*v) →
      Real.sqrt (2*c*v) ≤ min M ((1-κ)*Real.sqrt sobolevSq) →
      B*Real.sqrt (2*c*v) < 1 →
      ∀ (x y : ℕ → UnitTorus) (x₀ y₀ : Coordinates 4) (zₙ eₙ : ℕ → ℝ),
      Tendsto (fun n ↦ rareCandidateLift (r n) (x n)) atTop (𝓝 x₀) →
      Tendsto (fun n ↦ rareCandidateLift (r n) (y n)) atTop (𝓝 y₀) →
      Tendsto zₙ atTop (𝓝 z) → Tendsto eₙ atTop (𝓝 0) →
      (∀ᶠ n in atTop, (1-eₙ n)*zₙ n ≤
        physicalRoughKernelEnvelope (mul_pos hα (sq_pos_of_pos (hr n))) (r n) (V n) (x n) (y n)) → False := by
  obtain ⟨B,hB,hContr⟩ := exists_physicalOrdinary_selectedSchedule_contradiction hm hδ hα hα' hM
  refine ⟨B,hB,?_⟩
  intro Ω _ d S U₀ q cut hcut step ω R R₂ N hN hTalenti h κ z c v C hκ hκ₁ hz hz₁ hc hv hC
    P₀ Q₀ p G hP₀ hQ₀ hp hp₁ hG hLower hUpper hMono hRatio hEarlier a ha
    D X Eerr pErr Cerr barη hCerr hbarη hEerr
    r hr l hl U W V I qStep Tₙ t ht f Y Bad hFinal hOrder hAdj hStepLim hGap hW hW₂ hGrid hWin hZero
    hX hKeep hNorm hSob hBudget x y x₀ y₀ zₙ eₙ hx hy hzₙ he hObs
  let U' (j n : ℕ) : ScreeningPotentialSection Unit := (U j n).reindex (fun _ ↦ ω n) measurable_const
  have hWin' (j : ℕ) (M' : ℝ) (hM' : 1 ≤ M') : ∀ᶠ n in atTop,
      (∑ i ∈ physicalRoughWindowCells (N j n) 0 (r n) (l j n) M',
        (physicalRoughKernelSupremum (mul_pos hα (sq_pos_of_pos (hl j n))) (l j n)
          (effectivePotential (cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)) (W j n))
          (unitCoarseGridCentre (N j n) i))^2) ≤ C*(physicalRoughPolyLog (d.η j) M')^4 := by
    filter_upwards [hWin j M' hM'] with n hn
    have hCell (o : UnitTorus) := physicalScreeningRoughCell_eq_at_selected_time hm hα (d.hτ₀ j n) (U j n) (ω n) o
    calc
      _ = (∑ i ∈ physicalRoughWindowCells (N j n) 0 (r n) (l j n) M',
        (physicalScreeningRoughCell hm hα (hl j n) (U j n) (unitCoarseGridCentre (N j n) i) (ω n))^2) :=
        Finset.sum_congr rfl (fun i _ ↦ congrArg (·^2) (hCell (unitCoarseGridCentre (N j n) i)).symm)
      _ ≤ _ := hn
  obtain ⟨Slim,hStrongRaw⟩ :=
    d.exists_ordinaryStrongPotential_of_selected_windows (Ω := Unit) hm hδ hα hC U' (fun _ ↦ ()) R R₂
      N hN hGap hW hW₂ hGrid hWin'
  have hStrong (j : ℕ) (k : EuclideanRealL2) : Tendsto (fun n ↦ Tₙ j n k) atTop (𝓝 (Slim j k)) :=
    hStrongRaw j k
  have hReadout (j R Q i k : ℕ) : ∀ᶠ n in atTop,
      ⟪Tₙ j n (D.asLp R i),D.asLp Q k⟫_ℝ = Y (j,R,Q,i,k) n (ω n) := .of_forall fun _ ↦ rfl
  obtain ⟨Cweighted,hCweighted,hWeighted⟩ :=
    exists_weighted_approximation_of_rare_selected_readout (Ω := fun n ↦ Ω × (Fin (S n) → UnitTorusCandidate))
      D id strictMono_id ω d.η t d.hη₀ d.hη₁ ht d.hη
      hP₀ hp hCerr hbarη hLower pErr Slim Tₙ h (fun j n ↦ l j n/r n)
      (fun j ↦ d.relativeRadius_lim j) Y X Eerr hEerr hX hKeep
      (fun j R i ↦ hStrong j (D.asLp R i)) hReadout
  refine hContr d U₀ q cut hcut step ω R R₂ N hN hTalenti h hκ hκ₁ hz hz₁ hc hv hC
    hP₀ hQ₀ hp hp₁ hG hLower hUpper hMono hRatio hEarlier a ha hFinal hOrder hAdj hStepLim hGap hW hW₂
    hGrid hWin hZero ?_ hNorm hSob hBudget x y x₀ y₀ zₙ eₙ hx hy hzₙ he hObs
  intro k
  obtain ⟨B,hB,hk⟩ := hWeighted k
  refine ⟨Cweighted*B,pErr,mul_nonneg hCweighted hB,?_⟩
  intro j w u D' H hu hCompact hw hD hDecay hLim
  have heq : H = Slim j k.asLp := tendsto_nhds_unique hLim (hStrong j k.asLp)
  subst H
  exact (hk j w u D' hu hCompact hw hD hDecay).trans_eq (by ac_rfl)

end FixedMass

