import FixedMass.RareOrdinaryBoundedWeakEquation
import FixedMass.RareOrdinaryBoundedFormDomain
import FixedMass.RareOrdinaryPositiveThreshold
import FixedMass.PhysicalTerminalScheduleGap

/-! The bounded-zoom ordinary threshold is contradicted directly from
the locally uniform physical multiplier and the selected inverse. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private def rareOrdinary_observationScales (L : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n))
    (hL : Tendsto L atTop atTop) : RareRayleighScales where
  L := L
  τ := fun j n ↦ ((L n)⁻¹*(1/2:ℝ)^j)^2
  η := fun j ↦ (1/2:ℝ)^j
  hL₀ := hL₀
  hτ₀ := fun j n ↦ sq_pos_of_pos (mul_pos (inv_pos.mpr (hL₀ n).out) (pow_pos (by norm_num) _))
  hη₀ := fun j ↦ pow_pos (by norm_num) _
  hη₁ := fun j ↦ pow_le_one₀ (by norm_num) (by norm_num)
  hL := hL
  hη := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  hs := fun j ↦ tendsto_const_nhds.congr fun n ↦ by
    change ((1/2:ℝ)^j)^2 = (L n)^2*((L n)⁻¹*(1/2:ℝ)^j)^2
    rw [← mul_pow,← mul_assoc,mul_inv_cancel₀ (hL₀ n).out.ne',one_mul]

private theorem rareOrdinary_centeredInverse_observation
    {m : ℝ} (hm : 0 < m) (L : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n))
    (hL : Tendsto L atTop atTop) (A : ℕ → ℕ → UnitTorusOperator) (n : ℕ) :
    (rareOrdinary_observationScales L hL₀ hL).centeredInverse hm A 0 n =
      @rareCenteredRealize (L n) (hL₀ n)
        (@rareScaledScreenedInverse (L n) m ((L n)⁻¹^2) (hL₀ n) hm
          (sq_pos_of_pos (inv_pos.mpr (hL₀ n).out)) (A 0 n)) := by
  let d := rareOrdinary_observationScales L hL₀ hL
  have ht : d.τ 0 n = (L n)⁻¹^2 := by simp [d,rareOrdinary_observationScales]
  have hCongr {x y : ℝ} (hx : 0<x) (hy : 0<y) (h : x=y) :
      @rareScaledScreenedInverse (L n) m x (hL₀ n) hm hx (A 0 n) =
        @rareScaledScreenedInverse (L n) m y (hL₀ n) hm hy (A 0 n) := by
    subst y
    rfl
  change _ = _
  exact congrArg (@rareCenteredRealize (L n) (hL₀ n)) (hCongr (d.hτ₀ 0 n) _ ht)

private theorem rareOrdinary_boundedCorrection_eq {x y : ℝ} (hx : 0<x) (hy : 0<y) (h : x=y) :
    rareEuclideanCorrection hx = rareEuclideanCorrection hy := by
  subst y
  rfl

set_option maxHeartbeats 4100000 in
set_option maxRecDepth 3500 in
theorem exists_rareOrdinary_boundedZoom_contradiction_of_local_multiplier
    {m δ α M : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hM : 0 ≤ M) :
    ∃ B > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (L : ℕ → ℝ)
      (hL₀ : ∀ n, Fact (0 < L n)) (hL : Tendsto L atTop atTop)
      (U : ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω),
      let r (n : ℕ) := (L n)⁻¹
      let hr (n : ℕ) := inv_pos.mpr (hL₀ n).out
      let τ (n : ℕ) := (r n)^2
      let hτ (n : ℕ) := pow_pos (hr n) 2
      let V (n : ℕ) := effectivePotential (cutoffGreen m (τ n) hm (hτ n)) ((U n).operator (ω n))
      let A (n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
        (@rareScaledScreenedInverse (L n) m (τ n) (hL₀ n) hm (hτ n) ((U n).operator (ω n)))
      (∀ n, physicalScreeningGapAt m hm (hr n) δ ((U n).operator (ω n))) →
      ∀ (R : EuclideanRealL2 →L[ℝ] EuclideanRealL2),
      (∀ f g, Tendsto (fun n ↦ ⟪f,A n g⟫_ℝ) atTop (𝓝 ⟪f,R g⟫_ℝ)) →
      ∀ (hTalenti : TalentiSharpSobolev4) (h : Coordinates 4 → ℝ) (hh : MemLp h 2 volume) {κ z c v D : ℝ},
      0 < κ → κ ≤ 1 → 0 < z → z ≤ 1 → 0 ≤ c → 0 ≤ v →
      (∀ x, |h x| ≤ D) → (∫ x,(h x)^2) ≤ 2*(c*z^2)*v →
      Real.sqrt (2*c*v) ≤ min M ((1-κ)*Real.sqrt sobolevSq) → B*Real.sqrt (2*c*v) < 1 →
      (∀ M' (e : ℝ), 0<e → ∀ᶠ n in atTop, ∀ x ∈ closedBall (0:Coordinates 4) M',
        |(r n)^2*(U n).value (ω n,torusProjection4 1 (r n • x))-h x| < e) →
      ∀ (u v' : ℕ → Coordinates 4) (x y : Coordinates 4) (zₙ eₙ : ℕ → ℝ),
      Tendsto u atTop (𝓝 x) → Tendsto v' atTop (𝓝 y) →
      Tendsto zₙ atTop (𝓝 z) → Tendsto eₙ atTop (𝓝 0) →
      (∀ᶠ n in atTop, (1-eₙ n)*zₙ n ≤
        physicalRoughKernelEnvelope (mul_pos hα (sq_pos_of_pos (hr n))) (r n) (V n)
          (rareRoughCellProjection (r n) 0 (u n)) (rareRoughCellProjection (r n) 0 (v' n))) → False := by
  obtain ⟨B,hB,hMain⟩ := exists_rareOrdinary_positiveThreshold_contradiction_of_form_domain hm hδ hα hM
  refine ⟨B,hB,?_⟩
  intro Ω _ L hL₀ hL U ω r hr τ hτ V A hGap R hR hTalenti h hh κ z c v D hκ hκ₁ hz hz₁ hc hv
    hD hCost hSob hBudget hLocal u v' x y zₙ eₙ hu hv' hzₙ he hObs
  let d := rareOrdinary_observationScales L hL₀ hL
  let H := hh.toLp h
  have hH : ⇑H =ᵐ[volume] h := hh.coeFn_toLp
  have hGap' (n : ℕ) : physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (d.hτ₀ 0 n)) δ ((U n).operator (ω n)) := by
    have h : Real.sqrt (d.τ 0 n) = r n := by
      change Real.sqrt (((r n)*(1/2:ℝ)^0)^2) = _
      rw [pow_zero,mul_one,Real.sqrt_sq (hr n).le]
    exact (physicalScreeningGapAt_congr_radius hm h _).2 (hGap n)
  have hR' (f g : EuclideanRealL2) :
      Tendsto (fun n ↦ ⟪f,d.centeredInverse hm (fun _ n ↦ (U n).operator (ω n)) 0 n g⟫_ℝ) atTop (𝓝 ⟪f,R g⟫_ℝ) := by
    refine (hR f g).congr fun n ↦ ?_
    rw [rareOrdinary_centeredInverse_observation hm L hL₀ hL _ n]
  have hLocal' (M' e : ℝ) (he' : 0<e) : ∀ᶠ n in atTop, ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
      x ∈ closedBall (0:Coordinates 4) M' →
        |(d.baseline n)*(U n).value (ω n,torusProjection4 1 ((d.L n)⁻¹ • x))-H x| < e := by
    filter_upwards [hLocal M' e he'] with n hn
    filter_upwards [hH] with x hx hBall
    change |((L n)^2)⁻¹*(U n).value (ω n,torusProjection4 1 ((L n)⁻¹ • x))-H x| < e
    rw [hx,← inv_pow]
    exact hn x hBall
  have hEq := d.tested_weak_equation_of_local_multiplier hm hδ (fun _ ↦ U) ω 0 R H hGap' hR' hLocal'
  have hEq' (f k : RareWeakPDETest) :
      ⟪k.negativeLaplacianAsLp,R f.asLp⟫_ℝ+⟪k.asLp,rareEuclideanCorrection zero_lt_one (R f.asLp)⟫_ℝ -
        (∫ x,H x*k.value x*R f.asLp x) = ⟪k.asLp,f.asLp⟫_ℝ := by
    have hQ : d.correction 0 = rareEuclideanCorrection zero_lt_one :=
      rareOrdinary_boundedCorrection_eq _ _ (by simp [d,rareOrdinary_observationScales])
    simpa only [hQ,mul_assoc] using hEq f k
  have hIn : (∫ x,(H x)^2) = ∫ x,(h x)^2 :=
    integral_congr_ae (hH.mono fun _ hx ↦ congrArg (·^2) hx)
  have hNorm : ‖H‖ ≤ Real.sqrt (2*(c*z^2)*v) := by
    rw [← Real.sqrt_sq (norm_nonneg H),realL2_norm_sq_eq_integral H,hIn]
    exact Real.sqrt_le_sqrt hCost
  have hC : Real.sqrt (2*(c*z^2)*v) ≤ Real.sqrt (2*c*v) := by
    apply Real.sqrt_le_sqrt
    have hZ : z^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hz.le hz₁ 2
    have ht := mul_le_mul_of_nonneg_left hZ (show 0 ≤ 2*c*v by positivity)
    nlinarith only [ht]
  have hSize : ‖H‖ ≤ M := hNorm.trans (hC.trans (hSob.trans (min_le_left _ _)))
  have hSmall : Real.sqrt (∫ x,(H x)^2) ≤ (1-κ)*Real.sqrt sobolevSq := by
    rw [← realL2_norm_sq_eq_integral H,Real.sqrt_sq (norm_nonneg H)]
    exact hNorm.trans (hC.trans (hSob.trans (min_le_right _ _)))
  have hD' : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), |H x| ≤ D := hH.mono fun x hx ↦ hx ▸ hD x
  have hL₄ := rareOrdinary_form_domain_of_bounded_weak_equations hTalenti R
    (rareEuclideanCorrection zero_lt_one) H hD'
    (fun f k ↦ by simpa only [mul_assoc] using hEq' f k)
  exact hMain L hL₀ hL U ω hGap R hR hTalenti H hκ hκ₁ hz hc hv hSmall hSize hNorm hBudget
    hL₄ hEq' u v' x y zₙ eₙ hu hv' hzₙ he hObs

end FixedMass
