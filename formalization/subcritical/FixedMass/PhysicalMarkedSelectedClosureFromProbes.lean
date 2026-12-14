import FixedMass.RareMarkedSelectedContradiction
import FixedMass.RareGeometricObservedHistory
import FixedMass.PhysicalOrdinarySelectedClosureFromProbes

/-! The selected physical marked history uses the same weighted
potential approximation as the ordinary selected history. -/

open Filter Function MeasureTheory PAM4D Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance physicalMarkedClosureFromProbesUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 3500 in
theorem physicalMarked_selectedSchedule_contradiction_of_probes (d : RareRayleighScales)
    {Ω : Type} [MeasurableSpace Ω] {m δ α C B μ κ Jstar : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α < 1) (hC : 0 ≤ C) (hB : 0 < B)
    (hTalenti : TalentiSharpSobolev4) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hμ : 0 < μ)
    (hμJ : μ ≤ Jstar) (hBudget : 6*δ*Jstar < κ)
    {S : ℕ → ℕ} (U₀ : ℕ → ScreeningPotentialSection Ω) (q : ∀ n, Fin (S n) → ScreeningRadius)
    (head : ℕ → ℕ) (hHead : ∀ n, head n ≤ S n)
    (step : ℕ → ∀ n, Fin (S n)) (ω : ∀ n, Ω × (Fin (S n) → UnitTorusCandidate))
    (R R₂ : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (N : ℕ → ℕ → ℕ) (hN : ∀ j n, 0 < N j n)
    {P₀ Q₀ p G : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 ≤ Q₀) (hp : 0 < p) (hp₁ : p < 1) (hG : 1 ≤ G)
    (hLower : ∀ j, P₀*p^j ≤ d.η j) (hUpper : ∀ j, d.η j ≤ Q₀*p^j)
    (hMono : ∀ j, d.η (j+1) ≤ d.η j) (hRatio : ∀ j, α*(d.η j)^2 ≤ (d.η (j+1))^2)
    (hEarlier : ∀ j, d.η j ≤ G*d.η (j+1))
    (a : ℕ → ℝ) (ha : ∀ j, 0 < a j) (hStepLower : ∀ j, P₀*p^j ≤ a j) (hStepUpper : ∀ j, a j ≤ Q₀*p^j)
    (D : RareWeightedProbeFamily)
    (X : ∀ n, (Ω × (Fin (S n) → UnitTorusCandidate)) → ℕ → ℝ)
    (Eerr : RareWeightedTestIndex → ℕ → ℝ) (pErr : ℕ)
    {Cerr barη : ℝ} (hCerr : 0 ≤ Cerr) (hbarη : 0 < barη)
    (hEerr : ∀ i, d.η i.1 < barη → Tendsto (Eerr i) atTop (𝓝 0))
    (h : EuclideanRealL2)
    (hSmall : Real.sqrt (∫ x,(h x)^2) ≤ (1-κ)*Real.sqrt sobolevSq)
    {Ncover : ℕ}
    (domain : ℕ → Set UnitTorus) (z : ℕ → UnitTorusH1Ambient)
    (hz : ∀ n, z n ∈ unitTorusH10 (domain n))
    (y : ℕ → EuclideanRealL2) (e : EuclideanRealL2)
    (hyCenter : ∀ n, @centeredTorusL2Embedding (d.L n) (d.hL₀ n)
      (@rareCenteredTorusRestriction (d.L n) (d.hL₀ n) (y n)) = y n)
    (hyChart : ∀ n, @rareTorusRescaling (d.L n) (d.hL₀ n) (z n).1 = d.restriction n (y n))
    (hy : ∀ n, ‖y n‖ = 1)
    (hWeak : ∀ v, Tendsto (fun n => ⟪v,y n⟫_ℝ) atTop (𝓝 ⟪v,e⟫_ℝ))
    (hTight : ∀ ε > 0, ∃ M : ℝ, ∀ᶠ n in atTop,
      (∫ x in (closedBall 0 M)ᶜ, (y n x)^2) < ε^2) :
    let r (n : ℕ) := (d.L n)⁻¹
    let l (j n : ℕ) := Real.sqrt (d.τ j n)
    let hl (j n : ℕ) := Real.sqrt_pos.2 (d.hτ₀ j n)
    let hcut (j n : ℕ) : head n-j ≤ S n := (Nat.sub_le _ _).trans (hHead n)
    let U (j n : ℕ) := physicalScreeningOnSchedulePrefix m hm (U₀ n) (q n) (hcut j n)
    let W (j n : ℕ) := (U j n).operator (ω n)
    let I (j n : ℕ) := d.centeredInverse hm W j n
    let qStep (j n : ℕ) := physicalStagePrefix (q n) (step j n)
    let pStep (j n : ℕ) := screeningPrefixView (step j n).isLt (ω n)
    let Jstep (j n : ℕ) := physicalScreeningLastJump m hm (U₀ n) (qStep j n) (pStep j n)
    let Q (j n : ℕ) := q n (step j n)
    let cand (j n : ℕ) := (screeningLastView (pStep j n)).2
    let energy (j n : ℕ) := screeningEnergy m hm (Q j n)
      (physicalScreeningOnProduct m hm (U₀ n) (qStep j n ∘ Fin.castSucc))
      (screeningLastView (pStep j n)).1
    let centers (j n : ℕ) :=
      rareLiftedActiveCenters (Q j n).delta (fun z => ((cand j n).2 z).1) (fun z => ((cand j n).2 z).2)
        (energy j n) (fun z => rareCandidateLift (r n) (((cand j n).2 z).1))
    let Tₙ (j n : ℕ) := @rareCenteredRealize (d.L n) (d.hL₀ n)
      (@rareScaledSmoothedPotential (d.L n) m α (d.τ j n) (d.hL₀ n) hm hα.le (d.hτ₀ j n) (W j n))
    let t (j : ℕ) := α*(d.η j)^2
    let ht (j : ℕ) : 0 < t j := mul_pos hα (sq_pos_of_pos (d.hη₀ j))
    let f (i : ℕ) := rareLinearDiagonal (ht (rareWeightedProbeIndex i).1) (t (rareWeightedProbeIndex i).1)
      (D.leftLp i) (D.rightLp i)
    let Y (i : RareWeightedTestIndex) (n : ℕ) (w : Ω × (Fin (S n) → UnitTorusCandidate)) :=
      d.physicalOrdinaryWeightedKernelReadout hm hα.le D (fun j => (U j n).operator w) i n
    let Bad (i : RareWeightedTestIndex) (n : ℕ) :=
      if d.η i.1 < barη then
        {w | Cerr*(l i.1 n/r n)^2*(1+|Real.log (l i.1 n/r n)|)^pErr*
          (rareWeightedProbeNorm (D.test i.2.1 i.2.2.2.1)*rareWeightedProbeNorm (D.test i.2.2.1 i.2.2.2.2))
          +Eerr i n < ‖Y i n w-X n w (Encodable.encode i)‖}
      else ∅
    (∀ j, ∀ᶠ n in atTop, head n-j = (step j n).val+1 ∧ head n-(j+1) = (step j n).val) →
    (∀ j, Tendsto (fun n => (Q j n).radius/r n) atTop (𝓝 (a j))) →
    (∀ j n, (Q j n).width = B*(Q j n).radius) →
    (∀ j n, physicalScreeningGapAt m hm (hl j n) δ (W j n)) →
    (∀ j f g, Tendsto (fun n => ⟪f,I j n g⟫_ℝ) atTop (𝓝 ⟪f,R j g⟫_ℝ)) →
    (∀ j f g, Tendsto (fun n => ⟪f,(I j n*I j n) g⟫_ℝ) atTop (𝓝 ⟪f,R₂ j g⟫_ℝ)) →
    (∀ j n, 1/(N j n:ℝ) ≤ l j n) →
    (∀ j M, 1 ≤ M → ∀ᶠ n in atTop,
      (∑ i ∈ physicalRoughWindowCells (N j n) 0 (r n) (l j n) M,
        (physicalScreeningRoughCell hm hα (hl j n) (U j n) (unitCoarseGridCentre (N j n) i) (ω n))^2)
        ≤ C*(physicalRoughPolyLog (d.η j) M)^4) →
    (∀ v t : EuclideanRealL2, Tendsto (fun p => ⟪v,d.centeredMarkedGram hm hα W p t⟫_ℝ)
      rareIteratedLimit (𝓝 (μ*⟪v,t⟫_ℝ))) →
    (∀ i M, 0 ≤ M → ∀ᶠ n in atTop, ∃ E : Finset UnitTorus, E.card ≤ Ncover ∧
      ∀ x ∈ closedBall (0:UnitTorus) (r n*M), Jstep i n x ≠ 0 →
        ∃ z ∈ E, x ∈ closedBall z ((Q i n).radius/2)) →
    (∀ i (M : ℕ), ∀ᶠ n in atTop, cand i n ∉ hasLocalUncoveredCandidatePoint (Q i n) (0:UnitTorus) (r n*(M:ℝ))) →
    (∀ i (M : ℕ), (∀ᶠ n in atTop, centers i n ∩ closedBall 0 (M:ℝ) = ∅) ∨
      (∃ (K : ℕ → NonemptyCompacts (Coordinates 4)) (S : NonemptyCompacts (Coordinates 4)),
        (∀ᶠ n in atTop, (K n : Set (Coordinates 4)) = centers i n ∩ closedBall 0 (M:ℝ)) ∧
        Tendsto (fun n => hausdorffDist (K n : Set (Coordinates 4)) S) atTop (𝓝 0))) →
    (∀ i,Tendsto (fun n => X n (ω n) i) atTop (𝓝 ⟪f i,h⟫_ℝ)) →
    (∀ k, ∀ᶠ n in atTop, ω n ∉ rareWeightedExclusions Bad k n) →
    (∀ n, d.baseline n*graphScreenedEnergy m (d.baseline n) hm (d.baseline_pos n) (W 0 n) (z n) ≤ 6*δ) →
    False := by
  intro r l hl hcut U W I qStep pStep Jstep Q cand energy centers Tₙ t ht f Y Bad
    hAdj hStepLim hWidth hGap hW hW₂ hGrid hWin hGram hCover hNoHole hCenters hX hKeep hEnergy
  let U' (j n : ℕ) := (U j n).reindex (fun _ : Unit => ω n) measurable_const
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
        Finset.sum_congr rfl (fun i _ => congrArg (·^2) (hCell (unitCoarseGridCentre (N j n) i)).symm)
      _ ≤ _ := hn
  obtain ⟨Slim,hStrongRaw⟩ :=
    d.exists_ordinaryStrongPotential_of_selected_windows (Ω := Unit) hm hδ hα hC U' (fun _ => ()) R R₂
      N hN hGap hW hW₂ hGrid hWin'
  have hStrong (j : ℕ) (k : EuclideanRealL2) : Tendsto (fun n => Tₙ j n k) atTop (𝓝 (Slim j k)) :=
    hStrongRaw j k
  have hReadout (j R Q i k : ℕ) : ∀ᶠ n in atTop, ⟪Tₙ j n (D.asLp R i),D.asLp Q k⟫_ℝ =
      Y (j,R,Q,i,k) n (ω n) := .of_forall fun _ => rfl
  obtain ⟨Cweighted,hCweighted,hWeighted⟩ :=
    exists_weighted_approximation_of_rare_selected_readout (Ω := fun n => Ω × (Fin (S n) → UnitTorusCandidate))
      D id strictMono_id ω d.η t d.hη₀ d.hη₁ ht d.hη
      hP₀ hp hCerr hbarη hLower pErr Slim Tₙ h (fun j n => l j n/r n)
      (fun j => d.relativeRadius_lim j) Y X Eerr hEerr hX hKeep
      (fun j R i => hStrong j (D.asLp R i)) hReadout
  obtain ⟨_,_,hOrder,hStep⟩ :=
    physicalGeometric_observed_history_of_selected_steps hm S head hHead q U₀ ω step hAdj
  let ρStep (j n : ℕ) := (Q j n).radius/r n
  have hr (n : ℕ) : 0 < r n := inv_pos.mpr (d.hL₀ n).out
  have hρStep (j n : ℕ) : 0 < ρStep j n := div_pos (Q j n).radius_pos (hr n)
  have hRad (j n : ℕ) : (qStep j n (Fin.last (step j n).val)).radius = r n*ρStep j n := by
    change (Q j n).radius = r n*((Q j n).radius/r n)
    exact (mul_div_cancel₀ _ (hr n).ne').symm
  refine d.highZoom_rayleigh_contradiction_on_marked_selected_history hTalenti hκ hκ₁
    hm hδ hα hα' hC hB U' (fun _ => ()) R R₂ N hN (Ncover := Ncover)
    (fun j n => (step j n).val) (fun _ n => U₀ n) qStep pStep ρStep a hρStep ha hStepLim
    hP₀ hQ₀ hp hp₁ hG hLower hUpper hStepLower hStepUpper hMono hRatio hEarlier h hSmall
    hμ hμJ hBudget domain z hz y e hyCenter hyChart hy hWeak hTight hGap hOrder hW hW₂ hGrid hWin' hGram
    hRad hWidth hStep hCover hNoHole hCenters ?_ hEnergy
  intro k
  obtain ⟨B,hB,hk⟩ := hWeighted k
  refine ⟨Cweighted*B,pErr,mul_nonneg hCweighted hB,?_⟩
  intro j w u M H hu hCompact hw hM hDecay hLim
  have heq : H = Slim j k.asLp := tendsto_nhds_unique hLim (hStrong j k.asLp)
  subst H
  exact (hk j w u M hu hCompact hw hM hDecay).trans_eq (by ac_rfl)

end RareRayleighScales
end FixedMass
