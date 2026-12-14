import FixedMass.RareOrdinaryMultiscaleSelection
import FixedMass.PhysicalOrdinaryIntegerWindows

/-! Ordinary positive-threshold selection in the original product law.
Both the local absence of increments and the polynomial window bound
are consequences of the corresponding physical probability estimates. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6900000 in
set_option maxRecDepth 3500 in
theorem exists_physicalOrdinary_schedule_selection
    {m δ α c A z₁ T c₁ zLim v dRare : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hT : 0 ≤ T)
    (hc₁ : 0 ≤ c₁) (hzLim : 0 < zLim) (hv : 0 ≤ v) (hdRare : c₁*zLim^2 < dRare) :
    ∃ C > 0, ∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (φ : UnitTorusMollifier) (W : ∀ n, WhiteNoiseLaw (volume : Measure UnitTorus) (P n))
    (d : RareRayleighScales) (ell z zFloor : ℕ → ℝ) (hEll : Tendsto ell atTop atTop)
    (hz : Tendsto z atTop (𝓝 zLim)) (hzFloor : Tendsto zFloor atTop (𝓝 0))
    {strength B : ℝ} (hStrength : 0 < strength) (hB : 16 ≤ B)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    {S : ℕ → ℕ} (q : ∀ n, Fin (S n) → ScreeningRadius)
    (cut : ℕ → ℕ → ℕ) (hcut : ∀ j n, cut j n ≤ S n)
    (step : ℕ → ∀ n, Fin (S n)) (a : ℕ → ℝ) (ha : ∀ j, 0 < a j)
    (N : ℕ → ℕ → ℕ) (Bclamp ε C₀ : ℕ → ℝ) (hBclamp : ∀ n, 0 ≤ Bclamp n) (hε : ∀ n, 0 < ε n)
    (Extra : ℕ → ∀ n, Set (Ω n × (Fin (S n) → UnitTorusCandidate)))
    (X : ∀ n, (Ω n × (Fin (S n) → UnitTorusCandidate)) → ℕ → ℝ) (f : ℕ → EuclideanRealL2),
    let r (n : ℕ) := (d.L n)⁻¹
    let hr (n : ℕ) := inv_pos.mpr (d.hL₀ n).out
    let ρ (j n : ℕ) := Real.sqrt (d.τ j n)
    let hρ (j n : ℕ) := Real.sqrt_pos.2 (d.hτ₀ j n)
    let U₀ (n : ℕ) := clampedScreeningInitial (hBclamp n) strength (ε n) (C₀ n)
      (φ.sample (W n) (ε n)) (φ.measurable_sample (W n) (ε n))
    let u (j n : ℕ) := q n ∘ Fin.castLE (hcut j n)
    let USmall (j n : ℕ) := physicalScreeningOnProduct m hm (U₀ n) (u j n)
    let U (j n : ℕ) := physicalScreeningOnSchedulePrefix m hm (U₀ n) (q n) (hcut j n)
    let Turn (j n : ℕ) := q n (step j n)
    let uTurn (j n : ℕ) := q n ∘ Fin.castLE (step j n).isLt
    let Up (j n : ℕ) := physicalScreeningOnProduct m hm (U₀ n) (uTurn j n ∘ Fin.castSucc)
    let μ (n : ℕ) := physicalScreeningProductLaw (P n) (ell n) (q n)
    let μSmall (j n : ℕ) := physicalScreeningProductLaw (P n) (ell n) (u j n)
    let V (n : ℕ) (p : Ω n × (Fin (S n) → UnitTorusCandidate)) :=
      effectivePotential (cutoffGreen m ((r n)^2) hm (pow_pos (hr n) 2)) ((U 0 n).operator p)
    (∀ n, d.τ 0 n = (r n)^2) →
    (∀ᶠ n in atTop, r n ≤ 1 ∧ 2*Real.pi*r n ≤ 1 ∧ 4*(α*(r n)^2) ≤ 1 ∧
      2*Real.sqrt (2*α) ≤ 1/r n ∧ 0 < z n ∧ roughThreshold strength (ell n) k₀ ≤ z n ∧ z n ≤ 1) →
    (∀ j n, ∀ᵐ p ∂(μSmall j n), physicalScreeningGapAt m hm (hρ j n) δ ((USmall j n).operator p)) →
    (∀ᶠ n in atTop, Real.exp (-(c₁*ell n*(z n)^2)) ≤
      (μ n).real (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (hr n))) (r n) (z n) (V n) 0)ᶜ) →
    (∀ j, ∀ᶠ n in atTop, 0 < N j n ∧ 0 < ell n ∧ 0 ≤ zFloor n ∧ zFloor n ≤ z₁ ∧
      ρ j n ≤ r n ∧ ρ j n ≤ 1 ∧ 2*Real.pi*ρ j n ≤ 1 ∧ 4*(α*(ρ j n)^2) ≤ 1 ∧
      ρ j n/2 ≤ 1/(N j n:ℝ) ∧ 1/(N j n:ℝ) ≤ ρ j n ∧
      screeningScheduleInputReach (u j n)+ε n*φ.radius ≤ T*ρ j n) →
    (∀ j, ∀ᶠ n in atTop,
      let ht := mul_pos hα (sq_pos_of_pos (hρ j n))
      let K := cutoffGreen m ((ρ j n)^2) hm (pow_pos (hρ j n) 2)
      let VS := fun p ↦ effectivePotential K ((USmall j n).operator p)
      ∀ (x : UnitTorus) (z' : ℝ), z' ∈ Icc (zFloor n) z₁ →
        (μSmall j n) (physicalRoughKernelGood ht (ρ j n) z' VS x)ᶜ ≤
          ENNReal.ofReal (A*Real.exp (-(c*ell n*(z')^2)))) →
    (∀ j, Tendsto (fun n ↦ (Turn j n).radius/r n) atTop (𝓝 (a j))) →
    (∀ j, ∀ᶠ n in atTop, (Turn j n).width = B*(Turn j n).radius ∧ (Turn j n).width ≤ 8 ∧
      0 < (Turn j n).delta ∧ (Turn j n).radius/2 ≤ 1) →
    (∀ j, ∀ᶠ n in atTop, physicalScreeningProductLaw (P n) (ell n) (uTurn j n ∘ Fin.castSucc)
      {p | screeningEnergy m hm (Turn j n) (Up j n) p 0 < 5*(Turn j n).delta} ≤
        ENNReal.ofReal (Real.exp (-(dRare*ell n)))) →
    (∀ k, ∃ d₀ > c₁*zLim^2, ∀ᶠ n in atTop,
      μ n (Extra k n) ≤ ENNReal.ofReal (Real.exp (-d₀*ell n))) →
    (∀ (s : Finset ℕ) (b : s → ℚ) n θ,
      Integrable (fun p ↦ Real.exp ((θ*ell n)*∑ i : s, (b i : ℝ)*X n p i)) (μ n)) →
    (∀ (s : Finset ℕ) (b : s → ℚ) (θ η : ℝ), 0 < η → ∀ᶠ n in atTop,
      mgf (fun p ↦ ∑ i : s, (b i : ℝ)*X n p i) (μ n) (θ*ell n) ≤
        Real.exp ((θ^2*(v*‖∑ i : s, (b i : ℝ) • f i‖^2)/2+η)*ell n)) →
    ∃ (θ : ℕ → ℕ) (ω : ∀ n, Ω (θ n) × (Fin (S (θ n)) → UnitTorusCandidate)) (h : EuclideanRealL2)
      (R R₂ : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
      (x y : ℕ → UnitTorus) (x₀ y₀ : Coordinates 4) (e : ℕ → ℝ) (hθ : StrictMono θ),
      ‖h‖ ≤ Real.sqrt (2*(c₁*zLim^2)*v) ∧ Tendsto e atTop (𝓝 0) ∧
      (∀ j n, physicalScreeningGapAt m hm (hρ j (θ n)) δ ((U j (θ n)).operator (ω n))) ∧
      (∀ i,Tendsto (fun n ↦ X (θ n) (ω n) i) atTop (𝓝 ⟪f i,h⟫_ℝ)) ∧
      (∀ k,∀ᶠ n in atTop, ω n ∉ Extra k (θ n)) ∧
      (∀ j M : ℕ, ∀ᶠ n in atTop, ∀ p ∈ Metric.closedBall (0:UnitTorus) ((M:ℝ)*r (θ n)),
        physicalScreeningLastJump m hm (U₀ (θ n)) (uTurn j (θ n))
          (screeningPrefixView (step j (θ n)).isLt (ω n)) p = 0) ∧
      (∀ j M, 1 ≤ M → ∀ᶠ n in atTop,
        (∑ i ∈ physicalRoughWindowCells (N j (θ n)) 0 (r (θ n)) (ρ j (θ n)) M,
          (physicalScreeningRoughCell hm hα (hρ j (θ n)) (U j (θ n))
            (unitCoarseGridCentre (N j (θ n)) i) (ω n))^2) ≤ C*(physicalRoughPolyLog (d.η j) M)^4) ∧
      (∀ n, (1-e n)*z (θ n) < physicalRoughKernelEnvelope
        (mul_pos hα (sq_pos_of_pos (hr (θ n)))) (r (θ n)) (V (θ n) (ω n)) (x n) (y n)) ∧
      Tendsto (fun n ↦ rareCandidateLift (r (θ n)) (x n)) atTop (𝓝 x₀) ∧
      Tendsto (fun n ↦ rareCandidateLift (r (θ n)) (y n)) atTop (𝓝 y₀) ∧
      ∀ j, ‖R j‖ ≤ (d.η j)^2/δ ∧ ‖R₂ j‖ ≤ ((d.η j)^2/δ)^2 ∧
        let Rₙ := (d.subsequence θ hθ).centeredInverse hm (fun i n ↦ (U i (θ n)).operator (ω n)) j
        (∀ g k,Tendsto (fun n ↦ ⟪g,Rₙ n k⟫_ℝ) atTop (𝓝 ⟪g,R j k⟫_ℝ)) ∧
        (∀ g k,Tendsto (fun n ↦ ⟪g,(Rₙ n*Rₙ n) k⟫_ℝ) atTop (𝓝 ⟪g,R₂ j k⟫_ℝ)) := by
  let Pcost := c₁*zLim^2
  have hp : 0 ≤ Pcost := mul_nonneg hc₁ (sq_nonneg _)
  obtain ⟨D,hD,hWindow⟩ := exists_eventually_physicalScreeningRoughWindow_on_schedule_prefix hm hδ hα hc hA hz₁ hT hp
  refine ⟨16*D,by positivity,?_⟩
  intro Ω _ P _ φ W d ell z zFloor hEll hz hzFloor strength B hStrength hB k₀ hk₀ S q cut hcut
    step a ha N Bclamp ε C₀ hBclamp hε Extra X f r hr ρ hρ U₀ u USmall U Turn uTurn Up μ μSmall V hFinal
    hSc hGap hFail hRoughScale hRoughTail hStepRat hStepGeom hStepCost hExtra hInt hMgf
  let Q := (Pcost+dRare)/2
  have hPD : Pcost < dRare := hdRare
  have hQ : Q < dRare := by dsimp only [Q]; linarith only [hPD]
  have hPQ : Pcost < Q := by dsimp only [Q]; linarith only [hPD]
  have hZero :=
    eventually_exists_physicalOrdinaryRareWindow_on_selected_scales P φ W d ell hEll hm hB hQ q step a ha
      Bclamp ε (fun _ ↦ strength) C₀ hBclamp hε hStepRat hStepGeom hStepCost
  let J (j n : ℕ) (p : Ω n × (Fin (S n) → UnitTorusCandidate)) :=
    physicalScreeningLastJump m hm (U₀ n) (uTurn j n) (screeningPrefixView (step j n).isLt p)
  have hG (j n : ℕ) : ∀ᵐ p ∂μ n, physicalScreeningGapAt m hm (hρ j n) δ ((U j n).operator p) := by
    exact (measurePreserving_screeningPrefixView (P n) (ell n) (hcut j n) (q n)).quasiMeasurePreserving.ae (hGap j n)
  let BadWin (j M n : ℕ) : Set (Ω n × (Fin (S n) → UnitTorusCandidate)) :=
    {p | D*(physicalRoughPolyLog (d.η j) M)^4 <
      ∑ i ∈ physicalRoughWindowCells (N j n) 0 (r n) (ρ j n) M,
        (physicalScreeningRoughCell hm hα (hρ j n) (U j n) (unitCoarseGridCentre (N j n) i) p)^2}
  have hWin (j M : ℕ) : ∀ᶠ n in atTop, μ n (BadWin j M n) ≤
      ENNReal.ofReal (Real.exp (-((Pcost+1)*ell n))) := by
    exact hWindow P φ W (N := N j) (Nat.cast_nonneg M) (d.hη₀ j) hBclamp hε hr (hρ j)
      (d.relativeRadius_lim j) hEll hzFloor q (hcut j) (fun _ ↦ 0) (hRoughScale j)
      (.of_forall (hGap j)) (hRoughTail j)
  let Bad (k n : ℕ) : Set (Ω n × (Fin (S n) → UnitTorusCandidate)) :=
    if k%2=0 then Extra (k/2) n else BadWin (Nat.unpair (k/2)).1 (Nat.unpair (k/2)).2 n
  have hBad (k : ℕ) : ∃ J > Pcost, ∀ᶠ n in atTop, μ n (Bad k n) ≤
      ENNReal.ofReal (Real.exp (-J*ell n)) := by
    by_cases h : k%2=0
    · simpa only [Bad,if_pos h] using hExtra (k/2)
    · refine ⟨Pcost+1,by linarith,?_⟩
      simpa only [Bad,if_neg h,neg_mul] using hWin (Nat.unpair (k/2)).1 (Nat.unpair (k/2)).2
  obtain ⟨θ,ω,h,R,R₂,x,y,x₀,y₀,e,hθ,hh,he,hG',hX,hBad',hJ,hObs,hx,hy,hInv⟩ :=
    exists_physicalOrdinary_multiscale_selection μ d ell z hEll hm hδ hα hStrength hc₁ hzLim hv hz hk₀
      U J Bad X f hFinal hSc hG hFail hBad
      (fun j M ↦ ⟨Q,hPQ,by simpa only [neg_mul] using hZero j M⟩) hInt hMgf
  refine ⟨θ,ω,h,R,R₂,x,y,x₀,y₀,e,hθ,hh,he,hG',hX,?_,hJ,?_,hObs,hx,hy,hInv⟩
  · intro j
    have hEven (n : ℕ) : Bad (2*j) n = Extra j n := by
      simp only [Bad,if_pos (show (2*j)%2=0 by omega),show (2*j)/2=j by omega]
    exact (hBad' (2*j)).mono fun n hn ↦ (hEven (θ n)) ▸ hn
  · intro j
    refine physicalRoughWindowCells_nat_bounds_to_real (N j ∘ θ) (fun _ ↦ 0) (r ∘ θ) (ρ j ∘ θ)
      (fun n ↦ (hr (θ n)).le)
      (fun n i ↦ physicalScreeningRoughCell hm hα (hρ j (θ n)) (U j (θ n)) (unitCoarseGridCentre (N j (θ n)) i) (ω n))
      hD.le ?_
    intro M
    let k := Nat.pair j M
    have hOdd (n : ℕ) : Bad (2*k+1) n = BadWin j M n := by
      simp only [Bad,show (2*k+1)%2≠0 by omega,if_false,show (2*k+1)/2=k by omega,k,Nat.unpair_pair]
    filter_upwards [hBad' (2*k+1)] with n hn
    have h : ω n ∉ BadWin j M (θ n) := (hOdd (θ n)) ▸ hn
    exact le_of_not_gt h

end FixedMass
