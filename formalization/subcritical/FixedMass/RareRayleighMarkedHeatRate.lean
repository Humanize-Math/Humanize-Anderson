import FixedMass.RareRayleighHistoryHeatRate

/-! Heat regularity for the marked history with independent observation
and screening-stage radii. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance rareMarkedHistoryHeatUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3500 in
theorem exists_centeredInverse_heat_rate_from_marked_selected_history (d : RareRayleighScales)
    {Ω : Type} [MeasurableSpace Ω] {Ω₀ : Type*} [MeasurableSpace Ω₀] {m δ α C B : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α < 1) (hC : 0 ≤ C)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω)
    (R R₂ : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (N : ℕ → ℕ → ℕ) (hN : ∀ j n, 0 < N j n) {Ncover : ℕ}
    (n₀ : ℕ → ℕ → ℕ) (U₀ : ℕ → ℕ → ScreeningPotentialSection Ω₀)
    (Qstep : ∀ i n, Fin (n₀ i n+1) → ScreeningRadius)
    (sample : ∀ i n, Ω₀ × (Fin (n₀ i n+1) → UnitTorusCandidate))
    (ρstep : ℕ → ℕ → ℝ) (ηstep : ℕ → ℝ) (hρstep : ∀ i n, 0 < ρstep i n)
    (hηstep : ∀ i, 0 < ηstep i) (hStepLim : ∀ i, Tendsto (ρstep i) atTop (𝓝 (ηstep i)))
    {P Q q G : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (hq : 0 < q) (hq₁ : q < 1) (hG : 1 ≤ G)
    (hLower : ∀ j, P*q^j ≤ d.η j) (hUpper : ∀ j, d.η j ≤ Q*q^j)
    (hLowerStep : ∀ i, P*q^i ≤ ηstep i) (hUpperStep : ∀ i, ηstep i ≤ Q*q^i)
    (hMono : ∀ j, d.η (j+1) ≤ d.η j) (hRatio : ∀ j, α*(d.η j)^2 ≤ (d.η (j+1))^2)
    (hEarlier : ∀ j, d.η j ≤ G*d.η (j+1)) (f : RareWeakPDETest) :
    let r (n : ℕ) := (d.L n)⁻¹
    let l (j n : ℕ) := Real.sqrt (d.τ j n)
    let hl (j n : ℕ) := Real.sqrt_pos.2 (d.hτ₀ j n)
    let W (j n : ℕ) := (U j n).operator (ω n)
    let V (j n : ℕ) := effectivePotential (cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)) (W j n)
    let I (j n : ℕ) := d.centeredInverse hm W j n
    let u := R 0 f.asLp
    let y (n : ℕ) := I 0 n f.asLp
    let J (i n : ℕ) (x : UnitTorus) := physicalScreeningLastJump m hm (U₀ i n) (Qstep i n) (sample i n) x
    (∀ j n, physicalScreeningGapAt m hm (hl j n) δ (W j n)) →
    (∀ j n x, (U 0 n).value (ω n,x) ≤ (U j n).value (ω n,x)) →
    (∀ j f g, Tendsto (fun n ↦ ⟪f,I j n g⟫_ℝ) atTop (𝓝 ⟪f,R j g⟫_ℝ)) →
    (∀ j f g, Tendsto (fun n ↦ ⟪f,(I j n*I j n) g⟫_ℝ) atTop (𝓝 ⟪f,R₂ j g⟫_ℝ)) →
    (∀ j n, 1/(N j n:ℝ) ≤ l j n) →
    (∀ j M, 1 ≤ M → ∀ᶠ n in atTop,
      (∑ i ∈ physicalRoughWindowCells (N j n) 0 (r n) (l j n) M,
        (physicalRoughKernelSupremum (mul_pos hα (sq_pos_of_pos (hl j n))) (l j n)
          (V j n) (unitCoarseGridCentre (N j n) i))^2) ≤ C*(physicalRoughPolyLog (d.η j) M)^4) →
    (∀ i n, (Qstep i n (Fin.last (n₀ i n))).radius = r n*ρstep i n) →
    (∀ i n, (Qstep i n (Fin.last (n₀ i n))).width = B*(Qstep i n (Fin.last (n₀ i n))).radius) →
    (∀ i, ∀ᶠ n in atTop, W (i+1) n-W i n =
      (physicalScreeningLastJumpSection m hm (U₀ i n) (Qstep i n)).operator (sample i n)) →
    (∀ i M, 0 ≤ M → ∀ᶠ n in atTop, ∃ E : Finset UnitTorus, E.card ≤ Ncover ∧
      ∀ x ∈ closedBall (0:UnitTorus) ((d.L n)⁻¹*M), J i n x ≠ 0 →
        ∃ z ∈ E, x ∈ closedBall z ((Qstep i n (Fin.last (n₀ i n))).radius/2)) →
    ∃ B a : ℝ, 0 ≤ B ∧ 0 < a ∧ ∀ t > 0, ‖rareEuclideanHeatAtTime t u-u‖ ≤ B*t^a := by
  intro r l hl W V I u y J hGap hOrder hR hR₂ hGrid hWindow hRadius hWidth hStep hCover
  have hWeak (k : EuclideanRealL2) : Tendsto (fun n ↦ ⟪k,y n⟫_ℝ) atTop (𝓝 ⟪k,u⟫_ℝ) := hR 0 k f.asLp
  obtain ⟨a,M,ha,ha₁,hM,hMor,hMorU⟩ := d.exists_centeredInverse_morrey_uniform hm hδ hG U ω 0 hEarlier
    (fun j _ ↦ hGap j) (fun j _ ↦ hOrder j) f.asLp u hWeak
  let D := Real.sqrt M
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hD₂ : D^2 = M := Real.sq_sqrt hM
  have hMorU' (i : ℕ) : ∀ᶠ n in atTop, ∀ x : Coordinates 4,
      (∫ z in closedBall x (ηstep i), (y n z)^2) ≤ (D*(ηstep i)^a)^2 := by
    refine (hMorU (ηstep i) (hηstep i)).mono fun n hn x ↦ (hn x).trans_eq ?_
    rw [mul_pow,hD₂,← Real.rpow_natCast (ηstep i ^ a) 2,← Real.rpow_mul (hηstep i).le]
    norm_num [mul_comm (2:ℝ) a]
  obtain ⟨M₀,hM₀⟩ := f.compact.isBounded.subset_closedBall (0:Coordinates 4)
  have hf : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ closedBall 0 (max 0 M₀) → f.asLp x = 0 := by
    have hAE : ⇑f.asLp =ᵐ[(volume : Measure (Coordinates 4))] f.value := MemLp.coeFn_toLp _
    filter_upwards [hAE] with x hx hOut
    rw [hx]
    by_cases hz : f.value x = 0
    · exact hz
    · exact False.elim (hOut (closedBall_subset_closedBall (le_max_right _ _)
        (hM₀ (subset_tsupport _ hz))))
  have hTight := d.centeredInverse_tight_of_supported_source hm hδ U ω 0 (.of_forall (hGap 0)) f.asLp
    (le_max_left _ _) hf
  have hSupp (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
      x ∉ centeredFundamentalCell4 (d.L n) → y n x = 0 := by
    letI : Fact (0 < d.L n) := d.hL₀ n
    let E := centeredTorusL2Embedding (d.L n)
    let A := rareRealOperator (d.periodInverse hm W 0 n)
    let f₀ := A (E.toContinuousLinearMap.adjoint f.asLp)
    have hY : y n = E f₀ := rfl
    filter_upwards [centeredTorusL2Embedding_coe (d.L n) f₀] with x hx hOut
    rw [hY,hx,indicator_of_not_mem hOut]
  obtain ⟨D',hD',hAdded⟩ := exists_eventually_actual_centered_laterAddition_morrey_norm hm
    (show a < 2 by linarith only [ha₁]) hD hP hQ hq hq₁ d.L ηstep d.hL₀ d.hL hηstep hLowerStep hUpperStep W y
    ρstep hρstep hStepLim n₀ U₀ Qstep sample hRadius hWidth hSupp
    (fun ε hε ↦ by
      obtain ⟨M',hM'⟩ := hTight ε hε
      exact ⟨M',hM'.mono fun _ hn ↦ hn.le⟩)
    hMorU' hStep hCover
  have hQpos : 0 < Q := by
    have h := hUpper 0
    rw [pow_zero,mul_one] at h
    exact (d.hη₀ 0).trans_le h
  let E := D'*(P/Q)^(a-2)
  have hE : 0 ≤ E := mul_nonneg hD' (Real.rpow_nonneg (div_nonneg hP.le hQ) _)
  let A (j n : ℕ) := @rareCenteredRealize (d.L n) (d.hL₀ n)
    ((((d.L n)^2:ℝ)⁻¹:ℂ) • @rareTransportOperator (d.L n) (d.hL₀ n) (W j n-W 0 n))
  have hAdded' (j : ℕ) : ∀ᶠ n in atTop, ‖A j n (y n)‖ ≤ E*(d.η j)^(a-2) := by
    have hOrder' : (P/Q)*d.η j ≤ ηstep j := by
      calc
        _ ≤ (P/Q)*(Q*q^j) := mul_le_mul_of_nonneg_left (hUpper j) (div_nonneg hP.le hQ)
        _ = P*q^j := by field_simp [hQpos.ne'] <;> ring
        _ ≤ _ := hLowerStep j
    have hPower : (ηstep j)^(a-2) ≤ (P/Q)^(a-2)*(d.η j)^(a-2) := by
      refine (Real.rpow_le_rpow_of_nonpos (mul_pos (div_pos hP hQpos) (d.hη₀ j)) hOrder'
        (by linarith only [ha₁])).trans_eq ?_
      exact Real.mul_rpow (div_nonneg hP.le hQ) (d.hη₀ j).le
    exact (hAdded j).mono fun n hn =>
      (show ‖A j n (y n)‖ ≤ D'*(ηstep j)^(a-2) from hn).trans
        ((mul_le_mul_of_nonneg_left hPower hD').trans_eq (mul_assoc _ _ _).symm)
  obtain ⟨F,hF,hRate⟩ := d.exists_centeredInverse_heat_rate_of_actual_added_morrey hm hδ hα hα' hC
    U ω R R₂ N hN 0 hP hQ hq hq₁ hLower hUpper hMono hRatio ha (ha₁.trans (by norm_num)) hM hE f
    hGap hR hR₂ hGrid hWindow (fun x _ hs ↦ hMor x _ hs) hAdded'
  exact ⟨F,a/4,hF,by positivity,hRate⟩

end RareRayleighScales
end FixedMass
