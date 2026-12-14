import FixedMass.RareMarkedCenteredCoarseCells
import FixedMass.RareMarkedLocalPiecePairing
import FixedMass.RareActualLaterAdditionMorrey

/-! The tail bound for each tested increment of the actual screening
history, using its physical active-cell cover. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
namespace RareRayleighScales
noncomputable section

local instance rareMarkedActualPieceTailUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6200000 in
set_option maxRecDepth 3500 in
theorem exists_eventually_actual_marked_piece_test_bound_at_stage_radii
    (d : RareRayleighScales) {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {m δ α B P Q q a D K : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (hP : 0 < P) (hQ : 0 ≤ Q) (hq : 0 < q) (hq₁ : q < 1) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (ηstep : ℕ → ℝ) (hηstep : ∀ i, 0 < ηstep i)
    (hLo : ∀ i, P*q^i ≤ ηstep i) (hHi : ∀ i, d.η i ≤ Q*q^i)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω)
    (hGap : ∀ j n, physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (d.hτ₀ j n)) δ ((U j n).operator (ω n)))
    (k : RareWeakPDETest) (y : ℕ → EuclideanRealL2) {N : ℕ}
    (ρ : ℕ → ℕ → ℝ) (hρ : ∀ i n, 0 < ρ i n) (hρLim : ∀ i, Tendsto (ρ i) atTop (𝓝 (ηstep i)))
    (count : ℕ → ℕ → ℕ) (U₀ : ℕ → ℕ → ScreeningPotentialSection Ω₀)
    (Qstep : ∀ i n, Fin (count i n+1) → ScreeningRadius)
    (sample : ∀ i n, Ω₀ × (Fin (count i n+1) → UnitTorusCandidate))
    (hRadius : ∀ i n, (Qstep i n (Fin.last (count i n))).radius = (d.L n)⁻¹*ρ i n)
    (hWidth : ∀ i n, (Qstep i n (Fin.last (count i n))).width = B*(Qstep i n (Fin.last (count i n))).radius)
    (hSupp : ∀ n, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ centeredFundamentalCell4 (d.L n) → y n x = 0)
    (hY : ∀ᶠ n in atTop, ‖y n‖ ≤ K)
    (hMor : ∀ i, ∀ᶠ n in atTop, ∀ x : Coordinates 4,
      (∫ z in closedBall x (ηstep i), (y n z)^2) ≤ (D*(ηstep i)^a)^2) :
    let A (i n : ℕ) := (U i n).operator (ω n)
    let W := d.centeredMarkedResponse hm hα A
    let V (i n : ℕ) (x : UnitTorus) := physicalScreeningLastJump m hm (U₀ i n) (Qstep i n) (sample i n) x
    let R (i n : ℕ) := @rareCenteredRealize (d.L n) (d.hL₀ n)
      (((d.baseline n:ℝ):ℂ) • @rareTransportOperator (d.L n) (d.hL₀ n) (A (i+1) n-A i n)) (y n)
    (∀ i, ∀ᶠ n in atTop, A (i+1) n-A i n =
      (physicalScreeningLastJumpSection m hm (U₀ i n) (Qstep i n)).operator (sample i n)) →
    (∀ i M, 0 ≤ M → ∀ᶠ n in atTop, ∃ S : Finset UnitTorus, S.card ≤ N ∧
      ∀ x ∈ closedBall (0:UnitTorus) ((d.L n)⁻¹*M), V i n x ≠ 0 →
        ∃ z ∈ S, x ∈ closedBall z ((Qstep i n (Fin.last (count i n))).radius/2)) →
    ∃ C ≥ 0, ∀ j i, i < j → ∀ ε > 0, ∀ᶠ n in atTop,
      ‖⟪W (j,n) k.asLp,R i n⟫_ℝ‖ ≤ C*(ηstep i)^a+ε := by
  intro A W V R hStep hCover
  obtain ⟨Cw,hCw,hW,hOutside⟩ := d.exists_eventually_centeredMarked_probe_coarse_cells_at_stage_radii
    hm hδ hα hP hQ hq hq₁ ηstep hηstep hLo hHi U ω hGap k
  let C := 8*N*Cw*D
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro j i hi ε hε
  let r (n : ℕ) := (d.L n)⁻¹
  let t := ηstep i
  let K₁ := 8*t⁻¹^2
  let ε₁ := ε/(K₁*K+1)
  let a₁ (n : ℕ) (x : Coordinates 4) := (r n)^2*V i n (torusProjection4 1 (r n • x))
  have ht : 0 < t := hηstep i
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hε₁ : 0 < ε₁ := div_pos hε (add_pos_of_nonneg_of_pos (mul_nonneg hK₁ hK) zero_lt_one)
  obtain ⟨M,hM,hOut⟩ := hOutside j ε₁ hε₁
  have hR : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp d.hL
  have hInside := (show Tendsto (fun n => r n*(M+t)) atTop (𝓝 0) by
    simpa only [zero_mul] using hR.mul_const (M+t)).eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have hLolim := (hρLim i).eventually (Ioi_mem_nhds (half_lt_self ht))
  have hHilim := (hρLim i).eventually (Iio_mem_nhds (by linarith only [ht] : t < 2*t))
  filter_upwards [hStep i,hCover i M hM,hY,hMor i,hW j,hOut,hInside,hLolim,hHilim]
    with n hn hCoverN hYn hMorn hWn hOutn hInsideN hLon hHin
  letI : Fact (0 < d.L n) := d.hL₀ n
  have hr : 0 < r n := inv_pos.mpr (d.hL₀ n).out
  obtain ⟨S,hS,hCoverS⟩ := hCoverN
  have hCoverS' (x : UnitTorus) (hx : x ∈ closedBall 0 (r n*M)) (hV : V i n x ≠ 0) :
      ∃ z ∈ S, x ∈ closedBall z (r n*(ρ i n/2)) := by
    obtain ⟨z,hz,hNear⟩ := hCoverS x hx hV
    exact ⟨z,hz,by simpa only [hRadius i n,mul_div_assoc] using hNear⟩
  obtain ⟨center,hLocal⟩ := exists_rarePhysicalChart_cellCover_of_torus hr
    ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).2 (show ρ i n ≤ t*2 by simpa only [mul_comm] using hHin.le))
    hInsideN (V i n) S hS hCoverS'
  let Cells (v : Fin N) := closedBall (center v) t
  have hCells : ∀ x ∈ closedBall 0 M, a₁ n x ≠ 0 → ∃ z, x ∈ Cells z := hLocal
  let aPhys (x : Coordinates 4) :=
    rarePhysicalAddedCoefficient (r n) (ρ i n) B (Qstep i n (Fin.last (count i n))).delta
      (fun z => (((screeningLastView (sample i n)).2).2 z).1)
      (fun z => (((screeningLastView (sample i n)).2).2 z).2)
      (screeningEnergy m hm (Qstep i n (Fin.last (count i n)))
        (physicalScreeningOnProduct m hm (U₀ i n) (Qstep i n ∘ Fin.castSucc))
        (screeningLastView (sample i n)).1) x
  have hCoeff : aPhys = a₁ n := funext fun x =>
    rarePhysicalAddedCoefficient_eq_lastJump hm (U₀ i n) (Qstep i n) (sample i n) (hRadius i n) (hWidth i n) x
  have ha : Measurable (a₁ n) := by
    rw [← hCoeff]
    exact rarePhysicalAddedCoefficient_measurable _ _ _ _ _ _ _
  have hSize (x : Coordinates 4) : |a₁ n x| ≤ K₁ := by
    rw [← Real.norm_eq_abs,← hCoeff]
    refine (norm_rarePhysicalAddedCoefficient_le hr (hρ i n) _ _ _ _ _ _).trans ?_
    have hInv := inv_anti₀ (half_pos ht) (show t/2 ≤ ρ i n from hLon.le)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (hρ i n).le) hInv 2)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    dsimp only [K₁]
    field_simp [ht.ne']
    <;> ring
  have hProd : ⇑(R i n) =ᵐ[volume] fun x => a₁ n x*y n x := by
    have h := rareCentered_actualLastJump_coe (d.L n) hm (U₀ i n) (Qstep i n) (sample i n) (y n) (hSupp n)
    change ⇑(@rareCenteredRealize (d.L n) (d.hL₀ n)
      (((d.baseline n:ℝ):ℂ) • @rareTransportOperator (d.L n) (d.hL₀ n) (A (i+1) n-A i n)) (y n)) =ᵐ[volume] _
    rw [hn]
    simpa only [baseline,Complex.ofReal_inv] using h
  have hWcell (z : Fin N) : Real.sqrt (∫ x in Cells z, (W (j,n) k.asLp x)^2) ≤ Cw*t^2 :=
    (Real.sqrt_le_sqrt (hWn i hi.le (center z))).trans_eq
      (Real.sqrt_sq (mul_nonneg hCw (sq_nonneg t)))
  have hUcell (z : Fin N) : Real.sqrt (∫ x in Cells z,(y n x)^2) ≤ D*t^a :=
    (Real.sqrt_le_sqrt (hMorn (center z))).trans_eq
      (Real.sqrt_sq (mul_nonneg hD (Real.rpow_nonneg ht.le _)))
  have hWout : Real.sqrt (∫ x in (closedBall (0:Coordinates 4) M)ᶜ,(W (j,n) k.asLp x)^2) ≤ ε₁ :=
    (Real.sqrt_le_sqrt hOutn).trans_eq (Real.sqrt_sq hε₁.le)
  have hPair := rareMarked_inner_mul_le_of_local_cells M (a₁ n) ha hK₁ hSize
    (W (j,n) k.asLp) (y n) (R i n) hProd Cells (fun _ => isClosed_closedBall.measurableSet)
    hCells (fun _ => Cw*t^2) (fun _ => D*t^a) (fun _ => mul_nonneg hCw (sq_nonneg t))
    hWcell hUcell hε₁.le hWout hYn
  refine hPair.trans (add_le_add ?_ ?_)
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply le_of_eq
    dsimp only [K₁,C]
    calc
      _ = (t⁻¹^2*t^2)*(8*N*Cw*D*t^a) := by ring
      _ = _ := by rw [← mul_pow,inv_mul_cancel₀ ht.ne',one_pow,one_mul]
  · change K₁*(ε/(K₁*K+1))*K ≤ ε
    calc
      _ = ε*(K₁*K)/(K₁*K+1) := by ring
      _ ≤ _ := (div_le_iff₀ (by positivity : 0 < K₁*K+1)).mpr
        (by nlinarith only [hε.le])

end

theorem exists_eventually_actual_marked_piece_test_bound
    (d : RareRayleighScales) {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {m δ α B P Q q a D K : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (hP : 0 < P) (hQ : 0 ≤ Q) (hq : 0 < q) (hq₁ : q < 1) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hLo : ∀ i, P*q^i ≤ d.η i) (hHi : ∀ i, d.η i ≤ Q*q^i)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω)
    (hGap : ∀ j n, physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (d.hτ₀ j n)) δ ((U j n).operator (ω n)))
    (k : RareWeakPDETest) (y : ℕ → EuclideanRealL2) {N : ℕ}
    (ρ : ℕ → ℕ → ℝ) (hρ : ∀ i n, 0 < ρ i n) (hρLim : ∀ i, Tendsto (ρ i) atTop (𝓝 (d.η i)))
    (count : ℕ → ℕ → ℕ) (U₀ : ℕ → ℕ → ScreeningPotentialSection Ω₀)
    (Qstep : ∀ i n, Fin (count i n+1) → ScreeningRadius)
    (sample : ∀ i n, Ω₀ × (Fin (count i n+1) → UnitTorusCandidate))
    (hRadius : ∀ i n, (Qstep i n (Fin.last (count i n))).radius = (d.L n)⁻¹*ρ i n)
    (hWidth : ∀ i n, (Qstep i n (Fin.last (count i n))).width = B*(Qstep i n (Fin.last (count i n))).radius)
    (hSupp : ∀ n, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ centeredFundamentalCell4 (d.L n) → y n x = 0)
    (hY : ∀ᶠ n in atTop, ‖y n‖ ≤ K)
    (hMor : ∀ i, ∀ᶠ n in atTop, ∀ x : Coordinates 4,
      (∫ z in closedBall x (d.η i), (y n z)^2) ≤ (D*(d.η i)^a)^2) :
    let A (i n : ℕ) := (U i n).operator (ω n)
    let W := d.centeredMarkedResponse hm hα A
    let V (i n : ℕ) (x : UnitTorus) := physicalScreeningLastJump m hm (U₀ i n) (Qstep i n) (sample i n) x
    let R (i n : ℕ) := @rareCenteredRealize (d.L n) (d.hL₀ n)
      (((d.baseline n:ℝ):ℂ) • @rareTransportOperator (d.L n) (d.hL₀ n) (A (i+1) n-A i n)) (y n)
    (∀ i, ∀ᶠ n in atTop, A (i+1) n-A i n =
      (physicalScreeningLastJumpSection m hm (U₀ i n) (Qstep i n)).operator (sample i n)) →
    (∀ i M, 0 ≤ M → ∀ᶠ n in atTop, ∃ S : Finset UnitTorus, S.card ≤ N ∧
      ∀ x ∈ closedBall (0:UnitTorus) ((d.L n)⁻¹*M), V i n x ≠ 0 →
        ∃ z ∈ S, x ∈ closedBall z ((Qstep i n (Fin.last (count i n))).radius/2)) →
    ∃ C ≥ 0, ∀ j i, i < j → ∀ ε > 0, ∀ᶠ n in atTop,
      ‖⟪W (j,n) k.asLp,R i n⟫_ℝ‖ ≤ C*(d.η i)^a+ε :=
  d.exists_eventually_actual_marked_piece_test_bound_at_stage_radii hm hδ hα hP hQ hq hq₁ hD hK
    d.η d.hη₀ hLo hHi U ω hGap k y ρ hρ hρLim count U₀ Qstep sample hRadius hWidth hSupp hY hMor
end RareRayleighScales
end FixedMass
