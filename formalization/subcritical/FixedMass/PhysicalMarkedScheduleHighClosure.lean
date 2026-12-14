import FixedMass.PhysicalMarkedSelectedClosureFromProbes
import FixedMass.RareMarkedGeometricSelection
import FixedMass.RareMarkedActivationFamily
import FixedMass.RareMarkedResponseMargin
import FixedMass.PhysicalOrdinaryIntegerWindows

/-! The marked high-zoom contradiction on a single full-schedule sample.
The rare candidate geometry, graph Rayleigh witnesses, and all test
exclusions are retained on the same subsequence. -/

open Filter Function MeasureTheory Metric PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalMarkedScheduleHighClosureUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 9600000 in
set_option maxRecDepth 3500 in
theorem physicalMarked_highZoom_contradiction_on_schedule
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (WN : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m δ α c a B Bclamp strength ν t dRare Cwin : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α < 1)
    (hc : 0 < c) (ha : 1 < a) (hB : 16 ≤ B) (hBclamp : 0 ≤ Bclamp)
    (hs : 0 < strength) (hs' : strength < lambdaCritical) (hν : 0 < ν)
    (hν' : ν ≤ 1) (ht : t ≤ 1) (hdRare : 0 < dRare) (hCwin : 0 ≤ Cwin)
    (hTalenti : TalentiSharpSobolev4)
    (hBudget : 6*δ*responseFlow strength 1 < 1-Real.sqrt (1-ν))
    (d : RareRayleighScales)
    (ell ε R C₀ : ℕ → ℝ) (hEll : Tendsto ell atTop atTop) (hε : ∀ n, 0 < ε n)
    (hGeo : ∀ᶠ n in atTop, c*ε n ≤ R n ∧ R n ≤ 2 ∧ B*R n ≤ 8)
    (focus : ∀ n, Fin (screeningCount (c*ε n) a (R n)))
    (step : ℕ → ∀ n, Fin (screeningCount (c*ε n) a (R n)))
    (N : ℕ → ℕ → ℕ) (hN : ∀ j n, 0 < N j n)
    {P₀ Q₀ p G : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 ≤ Q₀) (hp : 0 < p) (hp' : p < 1) (hG : 1 ≤ G)
    (hLower : ∀ j, P₀*p^j ≤ d.η j) (hUpper : ∀ j, d.η j ≤ Q₀*p^j)
    (hMono : ∀ j, d.η (j+1) ≤ d.η j) (hRatio : ∀ j, α*(d.η j)^2 ≤ (d.η (j+1))^2)
    (hEarlier : ∀ j, d.η j ≤ G*d.η (j+1))
    (b : ℕ → ℝ) (hb : ∀ j, 0 < b j) (hStepLower : ∀ j, P₀*p^j ≤ b j)
    (hStepUpper : ∀ j, b j ≤ Q₀*p^j)
    (D : RareWeightedProbeFamily) (Eerr : RareWeightedTestIndex → ℕ → ℝ) (pErr : ℕ)
    {Cerr barη : ℝ} (hCerr : 0 ≤ Cerr) (hbarη : 0 < barη)
    (hEerr : ∀ i, d.η i.1 < barη → Tendsto (Eerr i) atTop (𝓝 0)) :
    let S n := screeningCount (c*ε n) a (R n)
    let Ωs n := Ω × (Fin (S n) → UnitTorusCandidate)
    let q n := geometricScreeningSteps (mul_pos hc (hε n)) ha (rFinal := R n) B δ
    let U₀ n := clampedScreeningInitial hBclamp strength (ε n) (C₀ n) (φ.sample WN (ε n))
      (φ.measurable_sample WN (ε n))
    let r n := (d.L n)⁻¹
    let cut (j n : ℕ) := (focus n).val-j
    let hcut (j n : ℕ) : cut j n ≤ S n := (Nat.sub_le _ _).trans (focus n).isLt.le
    let U j n := physicalScreeningOnSchedulePrefix m hm (U₀ n) (q n) (hcut j n)
    let M n := physicalScreeningProductLaw P (ell n) (q n)
    let rho j n := Real.sqrt (d.τ j n)
    let hRho j n := Real.sqrt_pos.2 (d.hτ₀ j n)
    let I := ldBudget strength ν t
    let v := varianceFlow strength t
    let Eraw n : Set (Ωs n) := {w | screeningEnergy m hm (q n (focus n)) (U 0 n) w 0 < 5*(q n (focus n)).delta}
    let E n : Set (Ωs n) := Eraw n ∩ {w | validScreeningSample w = w}
    ∀ (X : ∀ n, Ωs n → ℕ → ℝ) (MarkedBad : ℕ → ∀ n, Set (Ωs n)),
    let τ j := α*(d.η j)^2
    let τpos j : 0 < τ j := mul_pos hα (sq_pos_of_pos (d.hη₀ j))
    let f i := rareLinearDiagonal (τpos (rareWeightedProbeIndex i).1) (τ (rareWeightedProbeIndex i).1)
      (D.leftLp i) (D.rightLp i)
    let Y (i : RareWeightedTestIndex) (n : ℕ) (w : Ωs n) :=
      d.physicalOrdinaryWeightedKernelReadout hm hα.le D (fun j => (U j n).operator w) i n
    let BadOrd (i : RareWeightedTestIndex) (n : ℕ) : Set (Ωs n) :=
      if d.η i.1 < barη then
        {w | Cerr*(rho i.1 n/r n)^2*(1+|Real.log (rho i.1 n/r n)|)^pErr*
          (rareWeightedProbeNorm (D.test i.2.1 i.2.2.2.1)*rareWeightedProbeNorm (D.test i.2.2.1 i.2.2.2.2))
          +Eerr i n < ‖Y i n w-X n w (Encodable.encode i)‖}
      else ∅
    let BadWin (j K n : ℕ) : Set (Ωs n) :=
      {w | Cwin*(physicalRoughPolyLog (d.η j) K)^4 <
        ∑ i ∈ physicalRoughWindowCells (N j n) 0 (r n) (rho j n) K,
          (physicalScreeningRoughCell hm hα (hRho j n) (U j n) (unitCoarseGridCentre (N j n) i) w)^2}
    (∀ n, (q n (focus n)).radius = r n) →
    (∀ j, ∀ᶠ n in atTop, cut j n = (step j n).val+1 ∧ cut (j+1) n = (step j n).val) →
    (∀ j, Tendsto (fun n => (q n (step j n)).radius/r n) atTop (𝓝 (b j))) →
    (∀ j, ∀ᶠ n in atTop,
      let u := physicalStagePrefix (q n) (step j n) ∘ Fin.castSucc
      physicalScreeningProductLaw P (ell n) u
        {w | screeningEnergy m hm (q n (step j n)) (physicalScreeningOnProduct m hm (U₀ n) u) w 0
          < 5*(q n (step j n)).delta} ≤ ENNReal.ofReal (Real.exp (-(dRare*ell n)))) →
    (∀ b > I, ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-b*ell n)) ≤ M n (Eraw n)) →
    (∀ i, ∃ b > I, ∀ᶠ n in atTop, M n (BadOrd i n) ≤ ENNReal.ofReal (Real.exp (-b*ell n))) →
    (∀ j K, ∃ b > I, ∀ᶠ n in atTop, M n (BadWin j K n) ≤ ENNReal.ofReal (Real.exp (-b*ell n))) →
    (∀ k, ∃ b > I, ∀ᶠ n in atTop, M n (MarkedBad k n) ≤ ENNReal.ofReal (Real.exp (-b*ell n))) →
    (∀ j n, ∀ᵐ w ∂(M n), physicalScreeningGapAt m hm (hRho j n) δ ((U j n).operator w)) →
    (∀ j n, 1/(N j n:ℝ) ≤ rho j n) →
    (∀ (s : Finset ℕ) (z : s → ℚ) n t,
      Integrable (fun w => Real.exp ((t*ell n)*∑ k : s, (z k : ℝ)*X n w k)) (M n)) →
    (∀ (s : Finset ℕ) (z : s → ℚ) (t e : ℝ), 0 < e → ∀ᶠ n in atTop,
      mgf (fun w => ∑ k : s, (z k : ℝ)*X n w k) (M n) (t*ell n) ≤
        Real.exp ((t^2*(v*‖∑ k : s, (z k : ℝ) • f k‖^2)/2+e)*ell n)) →
    (∀ θ (hθ : StrictMono θ) (w : ∀ n, Ωs (θ n)),
      (∀ n, validScreeningSample (w n) = w n) →
      (∀ k, ∀ᶠ n in atTop, w n ∉ MarkedBad k (θ n)) →
      ∀ g h : EuclideanRealL2, Tendsto (fun p =>
        ⟪g,(d.subsequence θ hθ).centeredMarkedGram hm hα (fun j n => (U j (θ n)).operator (w n)) p h⟫_ℝ)
        rareIteratedLimit (𝓝 (responseFlow strength t * ⟪g,h⟫_ℝ))) →
    False := by
  intro S Ωs q U₀ r cut hcut U M rho hRho I v Eraw E X MarkedBad τ τpos f Y BadOrd BadWin
    hRad hAdj hStepRat hRare hEraw hOrd hWin hMarked hGap hGrid hInt hMgf hGram
  classical
  have hr n : 0 < r n := inv_pos.mpr (d.hL₀ n).out
  have hB₀ : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hWidth (j : ℕ) (n : ℕ) : (q n (step j n)).width = B*(q n (step j n)).radius := rfl
  have hFWidth (n : ℕ) : (q n (focus n)).width = B*(q n (focus n)).radius := rfl
  have hFDelta (n : ℕ) : (q n (focus n)).delta = δ := rfl
  obtain ⟨z,u,hRay⟩ := d.exists_normalized_marked_activation_family hm hB₀ hδ
    (fun n => q n (focus n)) (U 0) hRad hFWidth hFDelta
  have hE (b : ℝ) (hb : I < b) : ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-b*ell n)) ≤ M n (E n) :=
    (hEraw b hb).mono fun n hn => hn.trans_eq (measure_inter_conull (ae_validScreeningSample_eq P (ell n) (q n))).symm
  obtain ⟨hκ,hκ₁,_,hCost,hμ,hμJ⟩ := marked_activation_margins hs hs' hν hν' ht
  have hv : 0 ≤ v := div_nonneg (sq_nonneg _) (flowDenominator_pos hs hs' ht).le
  have hI : 0 ≤ I := by
    unfold I ldBudget
    exact mul_nonneg (sub_nonneg.mpr hν')
      (div_nonneg (by unfold sobolevSq; positivity) (mul_nonneg (by norm_num) hv))
  let Bad k n :=
    if k%3=0 then rareWeightedExclusions BadOrd (k/3) n
    else if k%3=1 then BadWin (Nat.unpair (k/3)).1 (Nat.unpair (k/3)).2 n else MarkedBad (k/3) n
  have hBad k : ∃ b > I, ∀ᶠ n in atTop, M n (Bad k n) ≤ ENNReal.ofReal (Real.exp (-b*ell n)) := by
    by_cases h₀ : k%3=0
    · have hOrd' : ∀ i, ∃ b > I, ∀ᶠ n in atTop, M n (BadOrd i n) ≤ ENNReal.ofReal (Real.exp (-(b*ell n))) := by
        simpa only [neg_mul] using hOrd
      simpa only [Bad,if_pos h₀,neg_mul] using rareWeightedExclusions_eventually_rate M ell I BadOrd hOrd' (k/3)
    by_cases h₁ : k%3=1
    · simpa only [Bad,if_neg h₀,if_pos h₁] using hWin (Nat.unpair (k/3)).1 (Nat.unpair (k/3)).2
    · simpa only [Bad,if_neg h₀,if_neg h₁] using hMarked (k/3)
  obtain ⟨Ncover,θ,w,h,e,T,S₂,hθ,hw,hh,he,hX,hWeak,hAvoid,hGap',hCover,hHole,hCenter,hInv⟩ :=
    exists_physicalMarkedRare_joint_selection φ WN hm hB hc ha hδ hdRare hBclamp hI hv d
      ell ε R r C₀ hEll hε hr step b hb hGeo U E Bad X f u hStepRat hRare hE hBad hGap
      (fun n w hw => (hRay n w hw.1).2.2.1) hInt hMgf
  have hValid n := (hw n).2
  have hRay' (n : ℕ) := hRay (θ n) (w n) (hw n).1
  have hOrd' k : ∀ᶠ n in atTop, w n ∉ rareWeightedExclusions BadOrd k (θ n) := by
    simpa only [Bad,show (3*k)%3=0 by omega,if_true,show (3*k)/3=k by omega] using hAvoid (3*k)
  have hMarked' k : ∀ᶠ n in atTop, w n ∉ MarkedBad k (θ n) := by
    simpa only [Bad,show (3*k+2)%3≠0 by omega,show (3*k+2)%3≠1 by omega,if_false,
      show (3*k+2)/3=k by omega] using hAvoid (3*k+2)
  have hWin' (j : ℕ) := physicalRoughWindowCells_nat_bounds_to_real (N j ∘ θ) (fun _ => 0)
    (r ∘ θ) (rho j ∘ θ) (fun n => (hr (θ n)).le)
    (fun n i => physicalScreeningRoughCell hm hα (hRho j (θ n)) (U j (θ n))
      (unitCoarseGridCentre (N j (θ n)) i) (w n)) (η := d.η j) hCwin (by
    intro K
    let k := Nat.pair j K
    have hIdx n : Bad (3*k+1) n = BadWin j K n := by
      have hMod : (3*k+1)%3=1 := by omega
      simp [Bad,hMod,show (3*k+1)/3=k by omega,k,Nat.unpair_pair]
    filter_upwards [hAvoid (3*k+1)] with n hn
    have hNot : w n ∉ BadWin j K (θ n) := (hIdx (θ n)) ▸ hn
    exact le_of_not_gt hNot)
  have hIntegral : Real.sqrt (∫ x,(h x)^2) = ‖h‖ := by
    have hEq : (∫ x,(h x)^2) = ‖h‖^2 := by
      rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
      simp only [RCLike.inner_apply, RCLike.conj_to_real, pow_two]
    rw [hEq,Real.sqrt_sq (norm_nonneg _)]
  have hSmall : Real.sqrt (∫ x,(h x)^2) ≤ (1-(1-Real.sqrt (1-ν)))*Real.sqrt sobolevSq := by
    rw [hIntegral,← hCost]
    exact hh
  let d' := d.subsequence θ hθ
  have hContr := d'.physicalMarked_selectedSchedule_contradiction_of_probes hm hδ hα hα'
    (show 0 ≤ 16*Cwin from mul_nonneg (by norm_num) hCwin) hB₀ hTalenti hκ hκ₁ hμ hμJ hBudget
    (U₀ ∘ θ) (fun n => q (θ n)) (fun n => (focus (θ n)).val) (fun n => (focus (θ n)).isLt.le)
    (fun j n => step j (θ n)) w T S₂ (fun j n => N j (θ n)) (fun j n => hN j (θ n))
    hP₀ hQ₀ hp hp' hG hLower hUpper hMono hRatio hEarlier b hb hStepLower hStepUpper
    D (fun n => X (θ n)) (fun i n => Eerr i (θ n)) pErr hCerr hbarη
    (fun i hi => (hEerr i hi).comp hθ.tendsto_atTop) h hSmall (Ncover := Ncover)
    (fun n => closedBall (0:UnitTorus) ((q (θ n) (focus (θ n))).width/2))
    (fun n => z (θ n) (w n)) (fun n => (hRay' n).1)
    (fun n => u (θ n) (w n)) e (fun n => (hRay' n).2.2.2.2.1) (fun n => (hRay' n).2.2.2.1)
    (fun n => (hRay' n).2.2.1) hWeak
    (fun ε hε' => ⟨B/2,.of_forall fun n => (hRay' n).2.2.2.2.2.trans_lt (sq_pos_of_pos hε')⟩)
  refine hContr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun j => hθ.tendsto_atTop.eventually (hAdj j)
  · exact fun j => (hStepRat j).comp hθ.tendsto_atTop
  · exact fun j n => hWidth j (θ n)
  · exact hGap'
  · exact fun j => (hInv j).1
  · exact fun j => (hInv j).2
  · exact fun j n => hGrid j (θ n)
  · exact hWin'
  · exact hGram θ hθ w hValid hMarked'
  · exact hCover
  · exact hHole
  · exact hCenter
  · exact hX
  · exact hOrd'
  · exact fun n => (hRay' n).2.1.le

end FixedMass
