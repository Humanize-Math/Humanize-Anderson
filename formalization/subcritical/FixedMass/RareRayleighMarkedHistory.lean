import FixedMass.RareRayleighMarkedApproximation
import FixedMass.RareMarkedActualPieceLimit
import FixedMass.RareMarkedActualPieceTail
import FixedMass.RareMarkedCenteredAdditionSum
import FixedMass.RareRayleighActualMorrey

/-! Passing all actual tested marked increments to the limit along one
selected screening history. -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance rareRayleighMarkedHistoryUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6200000 in
set_option maxRecDepth 3500 in
theorem tendsto_centered_marked_laterAddition_of_selected_history (d : RareRayleighScales)
    {Ω : Type} {Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] {m δ α B μ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α < 1) (hB : 0 < B)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω)
    {Ncover : ℕ} (count : ℕ → ℕ → ℕ) (U₀ : ℕ → ℕ → ScreeningPotentialSection Ω₀)
    (Qstep : ∀ i n, Fin (count i n+1) → ScreeningRadius)
    (sample : ∀ i n, Ω₀ × (Fin (count i n+1) → UnitTorusCandidate))
    {P Q q G : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (hq : 0 < q) (hq₁ : q < 1) (hG : 1 ≤ G)
    (hUpper : ∀ j, d.η j ≤ Q*q^j)
    (ρstep : ℕ → ℕ → ℝ) (ηstep : ℕ → ℝ) (hρstep : ∀ i n, 0 < ρstep i n)
    (hηstep : ∀ i, 0 < ηstep i) (hStepLim : ∀ i, Tendsto (ρstep i) atTop (𝓝 (ηstep i)))
    (hLowerStep : ∀ i, P*q^i ≤ ηstep i) (hUpperStep : ∀ i, ηstep i ≤ Q*q^i)
    (hEarlier : ∀ j, d.η j ≤ G*d.η (j+1)) (f k : RareWeakPDETest) (u : EuclideanRealL2)
    {χ : Coordinates 4 → ℝ} {R : ℝ}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχ₀ : ∀ x, 0 ≤ χ x) (hχ₁ : ∀ x, χ x ≤ 1)
    (hχR : ∀ x, χ x ≠ 0 → x ∈ closedBall 0 R)
    (hk : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), χ x ≠ 1 → k.asLp x = 0)
    (M : ℕ → ℝ) (hM : ∀ i, R+2*B*ηstep i < M i) (A₀ : ℕ → Set (Coordinates 4)) :
    let r (n : ℕ) := (d.L n)⁻¹
    let A (j n : ℕ) := (U j n).operator (ω n)
    let W := d.centeredMarkedResponse hm hα A
    let y (n : ℕ) := d.centeredInverse hm A 0 n f.asLp
    let V (i n : ℕ) (x : UnitTorus) := physicalScreeningLastJump m hm (U₀ i n) (Qstep i n) (sample i n) x
    let last (i n : ℕ) := Qstep i n (Fin.last (count i n))
    let w (i n : ℕ) := (screeningLastView (sample i n)).2
    let energy (i n : ℕ) := screeningEnergy m hm (last i n)
      (physicalScreeningOnProduct m hm (U₀ i n) (Qstep i n ∘ Fin.castSucc))
      (screeningLastView (sample i n)).1
    let centers (i n : ℕ) :=
      rareLiftedActiveCenters (last i n).delta (fun z => ((w i n).2 z).1) (fun z => ((w i n).2 z).2)
        (energy i n) (fun z => rareCandidateLift (r n) (((w i n).2 z).1)) ∩ closedBall 0 (M i)
    let a (i : ℕ) := μ*(∫ x,rareAddedPotential (A₀ i) (ηstep i) B x*(k.asLp x*u x))
    (∀ j n, physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (d.hτ₀ j n)) δ (A j n)) →
    (∀ j n x, (U 0 n).value (ω n,x) ≤ (U j n).value (ω n,x)) →
    (∀ v : EuclideanRealL2, Tendsto (fun n => ⟪v,y n⟫_ℝ) atTop (𝓝 ⟪v,u⟫_ℝ)) →
    (∀ v t : EuclideanRealL2,
      Tendsto (fun p => ⟪v,d.centeredMarkedGram hm hα A p t⟫_ℝ)
        rareIteratedLimit (𝓝 (μ*⟪v,t⟫_ℝ))) →
    (∀ i n, (last i n).radius = r n*ρstep i n) →
    (∀ i n, (last i n).width = B*(last i n).radius) →
    (∀ i, ∀ᶠ n in atTop, A (i+1) n-A i n =
      (physicalScreeningLastJumpSection m hm (U₀ i n) (Qstep i n)).operator (sample i n)) →
    (∀ i M', 0 ≤ M' → ∀ᶠ n in atTop, ∃ E : Finset UnitTorus, E.card ≤ Ncover ∧
      ∀ x ∈ closedBall (0:UnitTorus) ((d.L n)⁻¹*M'), V i n x ≠ 0 →
        ∃ z ∈ E, x ∈ closedBall z ((last i n).radius/2)) →
    (∀ i, ∀ᶠ n in atTop, w i n ∉ hasLocalUncoveredCandidatePoint (last i n) (0 : UnitTorus) (r n*R)) →
    (∀ i, ((∀ᶠ n in atTop, centers i n = ∅) ∧ A₀ i = ∅) ∨
      (∃ (C : ℕ → NonemptyCompacts (Coordinates 4)) (C₀ : NonemptyCompacts (Coordinates 4)),
        (∀ᶠ n in atTop, (C n : Set (Coordinates 4)) = centers i n) ∧ (C₀ : Set (Coordinates 4)) = A₀ i ∧
        Tendsto (fun n => hausdorffDist (C n : Set (Coordinates 4)) C₀) atTop (𝓝 0))) →
    Summable a ∧ Tendsto (fun p : ℕ × ℕ => ⟪W p k.asLp,
      @rareCenteredRealize (d.L p.2) (d.hL₀ p.2)
        (((d.baseline p.2:ℝ):ℂ) • @rareTransportOperator (d.L p.2) (d.hL₀ p.2)
          (A p.1 p.2-A 0 p.2)) (y p.2)⟫_ℝ) rareIteratedLimit (𝓝 (∑'i,a i)) := by
  intro r A W y V last w energy centers a hGap hOrder hWeak hGram hRadius hWidth hStep hCover hNoHole hCenters
  have hMorrey : ∃ β D : ℝ, 0 < β ∧ β ≤ 1/2 ∧ 0 ≤ D ∧
      (∀ x : Coordinates 4, ∀ s > 0, (∫ z in closedBall x s,(u z)^2) ≤ D*s^(2*β)) ∧
      ∀ s > 0, ∀ᶠ n in atTop, ∀ x : Coordinates 4,
        (∫ z in closedBall x s,(y n z)^2) ≤ D*s^(2*β) := by
    with_reducible
      exact d.exists_centeredInverse_morrey_uniform (Ω := Ω) hm hδ hG U ω 0 hEarlier
        (fun j _ n => hGap j n) (fun j _ n x => hOrder j n x) f.asLp u hWeak
  obtain ⟨β,D,hβ,hβ₁,hD,_,hMor⟩ := hMorrey
  let D₀ := Real.sqrt D
  have hD₀ : 0 ≤ D₀ := Real.sqrt_nonneg _
  have hD₂ : D₀^2 = D := Real.sq_sqrt hD
  have hMor' (i : ℕ) : ∀ᶠ n in atTop, ∀ x : Coordinates 4,
      (∫ z in closedBall x (ηstep i), (y n z)^2) ≤ (D₀*(ηstep i)^β)^2 := by
    refine (hMor (ηstep i) (hηstep i)).mono fun n hn x => (hn x).trans_eq ?_
    rw [mul_pow,hD₂,← Real.rpow_natCast (ηstep i ^ β) 2,← Real.rpow_mul (hηstep i).le]
    norm_num [mul_comm (2:ℝ) β]
  obtain ⟨K,hK⟩ := (Metric.isBounded_range_of_tendsto (d.s 0) (d.hs 0)).subset_closedBall (0 : ℝ)
  have hKn (n : ℕ) : d.s 0 n ≤ K := by
    have h := hK (mem_range_self n)
    rwa [Metric.mem_closedBall,dist_zero_right,Real.norm_of_nonneg (d.s_pos 0 n).le] at h
  let K₀ := (K/δ)*‖f.asLp‖
  have hK₀ : 0 ≤ K₀ := mul_nonneg (div_nonneg ((d.s_pos 0 0).le.trans (hKn 0)) hδ.le) (norm_nonneg _)
  have hY (n : ℕ) : ‖y n‖ ≤ K₀ := by
    have hGap' (v : UnitTorusDomain) : (δ/d.τ 0 n)*‖(v : UnitTorusL2)‖^2 ≤
        (⟪(v : UnitTorusL2),screenedOperator m (d.τ 0 n) hm (d.hτ₀ 0 n) (A 0 n) v⟫_ℂ).re := by
      simpa only [physicalScreeningGapAt,Real.sq_sqrt (d.hτ₀ 0 n).le] using hGap 0 n v
    have hh := d.centeredInverse_norm_le hm hδ A 0 n ((U 0 n).operator_inner_symmetric (ω n)) hGap'
    exact ((d.centeredInverse hm A 0 n).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (hh.trans (div_le_div_of_nonneg_right (hKn n) hδ.le)) (norm_nonneg _))
  obtain ⟨Kf,hKf⟩ := f.compact.isBounded.subset_closedBall (0 : Coordinates 4)
  have hf : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ closedBall 0 (max 0 Kf) → f.asLp x = 0 := by
    have hAE : ⇑f.asLp =ᵐ[(volume : Measure (Coordinates 4))] f.value := MemLp.coeFn_toLp _
    filter_upwards [hAE] with x hx hOut
    rw [hx]
    by_contra hn
    exact hOut (closedBall_subset_closedBall (le_max_right _ _) (hKf (subset_tsupport _ hn)))
  have hTight := d.centeredInverse_tight_of_supported_source hm hδ U ω 0 (.of_forall (hGap 0)) f.asLp
    (le_max_left _ _) hf
  have hSupp (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
      x ∉ centeredFundamentalCell4 (d.L n) → y n x = 0 := by
    letI : Fact (0 < d.L n) := d.hL₀ n
    let E := centeredTorusL2Embedding (d.L n)
    let Z := rareRealOperator (d.periodInverse hm A 0 n)
    let z := Z (E.toContinuousLinearMap.adjoint f.asLp)
    have hz : y n = E z := rfl
    filter_upwards [centeredTorusL2Embedding_coe (d.L n) z] with x hx hOut
    rw [hz,hx,indicator_of_not_mem hOut]
  obtain ⟨E,hE,hAdded⟩ := exists_eventually_actual_centered_laterAddition_morrey_norm hm
    (show β < 2 by linarith only [hβ₁]) hD₀ hP hQ hq hq₁ d.L ηstep d.hL₀ d.hL hηstep hLowerStep hUpperStep A y
    ρstep hρstep hStepLim count U₀ Qstep sample hRadius hWidth hSupp
    (fun ε hε => by
      obtain ⟨R',hR'⟩ := hTight ε hε
      exact ⟨R',hR'.mono fun _ hn => hn.le⟩)
    hMor' hStep hCover
  have hQpos : 0 < Q := by
    have h := hUpper 0
    rw [pow_zero,mul_one] at h
    exact (d.hη₀ 0).trans_le h
  let F := E*(P/Q)^(β-2)
  have hF : 0 ≤ F := mul_nonneg hE (Real.rpow_nonneg (div_nonneg hP.le hQ) _)
  let T (j n : ℕ) := @rareCenteredRealize (d.L n) (d.hL₀ n)
    (((d.baseline n:ℝ):ℂ) • @rareTransportOperator (d.L n) (d.hL₀ n) (A j n-A 0 n))
  have hBound (j : ℕ) : ∀ᶠ n in atTop, ‖T j n (y n)‖ ≤ F*(d.η j)^(β-2) := by
    have hOrder' : (P/Q)*d.η j ≤ ηstep j := by
      calc
        _ ≤ (P/Q)*(Q*q^j) := mul_le_mul_of_nonneg_left (hUpper j) (div_nonneg hP.le hQ)
        _ = P*q^j := by field_simp [hQpos.ne'] <;> ring
        _ ≤ _ := hLowerStep j
    have hPower : (ηstep j)^(β-2) ≤ (P/Q)^(β-2)*(d.η j)^(β-2) := by
      refine (Real.rpow_le_rpow_of_nonpos (mul_pos (div_pos hP hQpos) (d.hη₀ j)) hOrder'
        (by linarith only [hβ₁])).trans_eq ?_
      exact Real.mul_rpow (div_nonneg hP.le hQ) (d.hη₀ j).le
    refine (hAdded j).mono fun n hn => ?_
    have hT : ‖T j n (y n)‖ ≤ E*(ηstep j)^(β-2) := by
      simpa only [T,baseline,Complex.ofReal_inv] using hn
    exact hT.trans ((mul_le_mul_of_nonneg_left hPower hE).trans_eq (mul_assoc _ _ _).symm)
  have hApprox : Tendsto (fun p : ℕ × ℕ => ‖y p.2-W p u‖) rareIteratedLimit (𝓝 0) := by
    with_reducible
      exact d.tendsto_centeredInverse_marked_approximation_of_added_morrey hm hδ hα hα' hβ hF
        U ω 0 f u hGap hWeak hBound
  obtain ⟨C,hC,hTail⟩ := d.exists_eventually_actual_marked_piece_test_bound_at_stage_radii hm hδ hα
    hP hQ hq hq₁ hD₀ hK₀ ηstep hηstep hLowerStep hUpper U ω hGap k y ρstep hρstep hStepLim count U₀ Qstep sample hRadius
    hWidth hSupp (.of_forall hY) hMor' hStep hCover
  have hPiece (i : ℕ) := d.tendsto_actual_centered_marked_piece hm hδ hα hB (hηstep i) (hM i)
    U ω hGap i (ρstep i) (hρstep i) (hStepLim i) (count i) (U₀ i) (Qstep i) (sample i) (hRadius i) (hWidth i)
    k.asLp u y hSupp hχ hχc hχ₀ hχ₁ hχR hk (A₀ i) hGram hApprox (hStep i) (hNoHole i) (hCenters i)
  exact d.tendsto_centered_marked_laterAddition_of_piece_bounds_at_stage_radii hm hα hQ hq hq₁ hβ hC
    ηstep hηstep hUpperStep A y k.asLp a
    hPiece hTail

end RareRayleighScales
end FixedMass
