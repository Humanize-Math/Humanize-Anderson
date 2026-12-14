import FixedMass.RareMarkedPhysicalAdditionLimit
import FixedMass.RareActualLaterAdditionMorrey

/-! The tested limit of an individual actual screened increment, with the
physical coefficient identified from its own selected active centers. -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
namespace RareRayleighScales
noncomputable section

local instance rareMarkedActualPieceLimitUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6200000 in
set_option maxRecDepth 3500 in
theorem tendsto_actual_centered_marked_piece
    (d : RareRayleighScales) {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {m δ α B η₀ μ R M : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (hB : 0 < B) (hη₀ : 0 < η₀) (hM : R+2*B*η₀ < M)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω)
    (hGap : ∀ j n, physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (d.hτ₀ j n)) δ ((U j n).operator (ω n)))
    (i : ℕ) (η : ℕ → ℝ) (hη : ∀ n, 0 < η n) (hηLim : Tendsto η atTop (𝓝 η₀))
    (count : ℕ → ℕ) (U₀ : ℕ → ScreeningPotentialSection Ω₀)
    (Qstep : ∀ n, Fin (count n+1) → ScreeningRadius)
    (sample : ∀ n, Ω₀ × (Fin (count n+1) → UnitTorusCandidate))
    (hRadius : ∀ n, (Qstep n (Fin.last (count n))).radius = (d.L n)⁻¹*η n)
    (hWidth : ∀ n, (Qstep n (Fin.last (count n))).width = B*(Qstep n (Fin.last (count n))).radius)
    (k u : EuclideanRealL2) (y : ℕ → EuclideanRealL2)
    (hSupp : ∀ n, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ centeredFundamentalCell4 (d.L n) → y n x = 0)
    {χ : Coordinates 4 → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (h₀ : ∀ x, 0 ≤ χ x) (h₁ : ∀ x, χ x ≤ 1) (hχR : ∀ x, χ x ≠ 0 → x ∈ closedBall 0 R)
    (hk : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), χ x ≠ 1 → k x = 0)
    (A₀ : Set (Coordinates 4)) :
    let r (n : ℕ) := (d.L n)⁻¹
    let A (j n : ℕ) := (U j n).operator (ω n)
    let W := d.centeredMarkedResponse hm hα A
    let Bₗ (n : ℕ) := @rareCenteredRealize (d.L n) (d.hL₀ n)
      (((d.baseline n:ℝ):ℂ) • @rareTransportOperator (d.L n) (d.hL₀ n) (A (i+1) n-A i n))
    let last (n : ℕ) := Qstep n (Fin.last (count n))
    let w (n : ℕ) := (screeningLastView (sample n)).2
    let V (n : ℕ) := physicalScreeningOnProduct m hm (U₀ n) (Qstep n ∘ Fin.castSucc)
    let energy (n : ℕ) := screeningEnergy m hm (last n) (V n) (screeningLastView (sample n)).1
    let centers (n : ℕ) :=
      rareLiftedActiveCenters (last n).delta (fun z => ((w n).2 z).1) (fun z => ((w n).2 z).2)
        (energy n) (fun z => rareCandidateLift (r n) (((w n).2 z).1)) ∩ closedBall 0 M
    (∀ i' t : EuclideanRealL2,
      Tendsto (fun p => ⟪i',d.centeredMarkedGram hm hα A p t⟫_ℝ)
        rareIteratedLimit (𝓝 (μ*⟪i',t⟫_ℝ))) →
    Tendsto (fun p => ‖y p.2-W p u‖) rareIteratedLimit (𝓝 0) →
    (∀ᶠ n in atTop, A (i+1) n-A i n =
      (physicalScreeningLastJumpSection m hm (U₀ n) (Qstep n)).operator (sample n)) →
    (∀ᶠ n in atTop, w n ∉ hasLocalUncoveredCandidatePoint (last n) (0 : UnitTorus) (r n*R)) →
    ((∀ᶠ n in atTop, centers n = ∅) ∧ A₀ = ∅) ∨
      (∃ (C : ℕ → NonemptyCompacts (Coordinates 4)) (C₀ : NonemptyCompacts (Coordinates 4)),
        (∀ᶠ n in atTop, (C n : Set (Coordinates 4)) = centers n) ∧ (C₀ : Set (Coordinates 4)) = A₀ ∧
        Tendsto (fun n => hausdorffDist (C n : Set (Coordinates 4)) C₀) atTop (𝓝 0)) →
    Tendsto (fun p => ⟪W p k,Bₗ p.2 (y p.2)⟫_ℝ) rareIteratedLimit
      (𝓝 (μ*(∫ x,rareAddedPotential A₀ η₀ B x*(k x*u x)))) := by
  intro r A W Bₗ last w V energy centers hWeak hY hStep hNoHole hCenters
  let a (n : ℕ) (x : Coordinates 4) :=
    rarePhysicalAddedCoefficient (r n) (η n) B (last n).delta (fun z => ((w n).2 z).1)
      (fun z => ((w n).2 z).2) (energy n) x
  have hr (n : ℕ) : 0 < r n := inv_pos.mpr (d.hL₀ n).out
  have hA (n : ℕ) : Measurable (a n) := rarePhysicalAddedCoefficient_measurable _ _ _ _ _ _ _
  let K := 8*η₀⁻¹^2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hAB : ∀ᶠ p : ℕ × ℕ in rareIteratedLimit, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖a p.2 x‖ ≤ K := by
    apply Filter.eventually_curry_iff.2
    refine .of_forall fun _ => ?_
    filter_upwards [hηLim.eventually (Ioi_mem_nhds (half_lt_self hη₀))] with n hn
    refine .of_forall fun x => (norm_rarePhysicalAddedCoefficient_le (hr n) (hη n) _ _ _ _ _ _).trans ?_
    have hInv := inv_anti₀ (half_pos hη₀) hn.le
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (hη n).le) hInv 2)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    dsimp only [K]
    field_simp [hη₀.ne']
    <;> ring
  have hR : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp d.hL
  have hSize : Tendsto (fun n => R+2*B*η n) atTop (𝓝 (R+2*B*η₀)) :=
    (hηLim.const_mul (2*B)).const_add R
  have hInside : ∀ᶠ n in atTop, r n*(R+2*B*η n) < 1/2 := by
    have h := hR.mul hSize
    rw [zero_mul] at h
    exact h.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have haEq : ∀ᶠ p : ℕ × ℕ in rareIteratedLimit, ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
      χ x ≠ 0 → a p.2 x = rareAddedPotential (centers p.2) (η p.2) B x := by
    apply Filter.eventually_curry_iff.2
    refine .of_forall fun _ => ?_
    filter_upwards [hNoHole,hInside,hSize.eventually_le_const hM] with n hn hIn hSizeN
    refine .of_forall fun x hx => ?_
    exact rarePhysicalAddedCoefficient_eq_window_of_no_hole (last n) (w n) (hr n) (hη n)
      ((hWidth n).trans (congrArg (B*·) (hRadius n))) (last n).delta (energy n)
      hn hIn hSizeN x (hχR x hx)
  have hGap' (j n : ℕ) (v : UnitTorusDomain) : (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) (A j n) v⟫_ℂ).re := by
    simpa only [physicalScreeningGapAt,Real.sq_sqrt (d.hτ₀ j n).le] using hGap j n v
  have hLim := d.tendsto_physical_centered_marked_local_addition hm hδ hα U (fun _ => ω) hGap'
    centers A₀ hCenters η hη₀ hB hηLim μ hWeak (fun p => a p.2) (fun p => hA p.2) hK hAB
    hχ hχc h₀ h₁ haEq k u hk (fun p => y p.2) hY
  refine hLim.congr' ?_
  apply Filter.eventually_curry_iff.2
  refine .of_forall fun j => hStep.mono fun n hn => ?_
  letI : Fact (0 < d.L n) := d.hL₀ n
  have hProd : ⇑(Bₗ n (y n)) =ᵐ[volume] fun x => a n x*y n x := by
    have h := rareCentered_actualLastJump_coe (d.L n) hm (U₀ n) (Qstep n) (sample n) (y n) (hSupp n)
    have h' : ⇑(@rareCenteredRealize (d.L n) (d.hL₀ n)
        (((d.baseline n:ℝ):ℂ) • @rareTransportOperator (d.L n) (d.hL₀ n)
          ((physicalScreeningLastJumpSection m hm (U₀ n) (Qstep n)).operator (sample n))) (y n)) =ᵐ[volume]
        fun x => (r n)^2*physicalScreeningLastJump m hm (U₀ n) (Qstep n) (sample n)
          (torusProjection4 1 (r n • x))*y n x := by
      simpa only [baseline,Complex.ofReal_inv] using h
    change ⇑(@rareCenteredRealize (d.L n) (d.hL₀ n)
      (((d.baseline n:ℝ):ℂ) • @rareTransportOperator (d.L n) (d.hL₀ n) (A (i+1) n-A i n)) (y n)) =ᵐ[volume] _
    rw [hn]
    refine h'.trans ?_
    refine .of_forall fun x => ?_
    exact congrArg (·*y n x) ((rarePhysicalAddedCoefficient_eq_lastJump hm (U₀ n) (Qstep n) (sample n)
      (hRadius n) (hWidth n) x).symm)
  change (∫ x, a n x*(W (j,n) k x*y n x)) = ⟪W (j,n) k,Bₗ n (y n)⟫_ℝ
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hProd] with x hx
  rw [hx,RCLike.inner_apply',RCLike.conj_to_real]
  ring

end
end RareRayleighScales
end FixedMass
