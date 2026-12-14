import FixedMass.RareRayleighDilationTail
import FixedMass.ScreeningWeightCube

/-! A fixed compact Euclidean source yields uniformly small tails
for the actual inverse at each fixed relative screening scale. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

theorem exists_centeredInverse_exp_tail_of_supported_source (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω) (j : ℕ)
    (hGap : ∀ᶠ n in atTop, physicalScreeningGapAt m hm
      (Real.sqrt_pos.mpr (d.hτ₀ j n)) δ ((U j n).operator (ω n)))
    (f : EuclideanRealL2) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hf : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ Metric.closedBall 0 M₀ → f x = 0) :
    let A (i n : ℕ) := (U i n).operator (ω n)
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ᶠ n in atTop, ∀ M : ℝ, 0 ≤ M →
      (∫ x in (Metric.closedBall 0 M)ᶜ, (d.centeredInverse hm A j n f x)^2) ≤ (C*Real.exp (-c*M))^2 := by
  intro A
  let r (n : ℕ) := Real.sqrt (d.τ j n)
  have hr (n : ℕ) : 0 < r n := Real.sqrt_pos.mpr (d.hτ₀ j n)
  have hrEq (n : ℕ) : (r n)^2 = d.τ j n := Real.sq_sqrt (d.hτ₀ j n).le
  have hrLim : Tendsto r atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp (d.raw_time_lim j)
  let η := d.η j
  have hη : 0 < η := d.hη₀ j
  have hLength : Tendsto (fun n => d.L n*r n) atTop (𝓝 η) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp (d.hs j)
    rw [Real.sqrt_sq hη.le] at h
    exact h.congr' (.of_forall fun n => by
      change Real.sqrt ((d.L n)^2*d.τ j n) = d.L n*Real.sqrt (d.τ j n)
      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (d.hL₀ n).out.le])
  have hLen₁ := hLength.eventually (Ioi_mem_nhds (show η/2 < η by linarith only [hη]))
  have hLen₂ := hLength.eventually (Iio_mem_nhds (show η < 2*η by linarith only [hη]))
  have hS := (d.hs j).eventually (Iio_mem_nhds (lt_add_one (η^2)))
  have hr₁ := hrLim.eventually (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))
  have hr₂ := hrLim.eventually (Iio_mem_nhds (show (0:ℝ) < (2*Real.pi)⁻¹ by positivity))
  obtain ⟨κ,hκ,hWeight⟩ := exists_physicalScreenedInverse_radial_weight_bound hm hδ zero_lt_one
  let B := κ*(1+4*Real.pi*M₀/η)
  let c := κ/(3*η)
  let C := (2/δ)*(η^2+1)*Real.exp B*‖f‖
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨C,c,by dsimp only [C]; positivity,hc,?_⟩
  filter_upwards [hGap,hLen₁,hLen₂,hS,hr₁,hr₂] with n hGapn h₁ h₂ hs hSmallr hSmallr'
  intro M hM
  let L := d.L n
  letI : Fact (0 < L) := d.hL₀ n
  have hL : 0 < L := Fact.out
  let J := rareTorusRescaling L
  let g := J.symm (rareCenteredComplexRestriction L f)
  let R := screenedInverse m ((r n)^2) hm (pow_pos (hr n) 2) (A j n)
  let ψ := screeningDistanceWeight 0 (r n) κ
  let E := Metric.closedBall (0 : UnitTorus) (L⁻¹*M₀)
  let F := (Metric.closedBall (0 : UnitTorus) (L⁻¹*M))ᶜ
  let hF : MeasurableSet F := Metric.isClosed_closedBall.measurableSet.compl
  have hGr : ∀ᵐ z ∂(volume : Measure UnitTorus), z ∉ E → g z = 0 :=
    rareTorusUnscaling_restriction_support L f hf
  have hg : ‖g‖ ≤ ‖f‖ := by
    rw [show ‖g‖ = ‖rareCenteredComplexRestrictionCLM L f‖ by
      rw [rareCenteredComplexRestrictionCLM_apply]; exact J.symm.norm_map _]
    refine ((rareCenteredComplexRestrictionCLM L).le_opNorm f).trans ?_
    have h := mul_le_mul_of_nonneg_right (rareCenteredComplexRestrictionCLM_norm_le L) (norm_nonneg f)
    simpa only [one_mul] using h
  have hrSmall : 2*Real.pi*r n ≤ 1 := by
    have hPi : 0 < 2*Real.pi := by positivity
    have h := mul_le_mul_of_nonneg_left hSmallr'.le hPi.le
    rwa [mul_inv_cancel₀ hPi.ne'] at h
  have hW := (hWeight (hr n) hSmallr.le hrSmall (U j n) (ω n) hGapn 0).2 g
  let a := (κ/r n)*(2*(L⁻¹*M)/3)
  let b := (κ/r n)*(r n+2*Real.pi*(L⁻¹*M₀))
  have hE (z : UnitTorus) (hz : z ∈ E) : ψ z ≤ b := by
    apply (screeningDistanceWeight_bounds 0 z (hr n) hSmallr.le hκ.le).2.trans
    exact mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
      (Metric.mem_closedBall.mp hz) (by positivity)) _) (by positivity)
  have hSep (z : UnitTorus) (hz : z ∈ F) : a ≤ ψ z := by
    apply le_trans _ (screeningDistanceWeight_bounds 0 z (hr n) hSmallr.le hκ.le).1
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact le_of_not_ge (fun h => hz (Metric.mem_closedBall.mpr h))
  have hBound := norm_restricted_screenedInverse_le_of_weight ψ R hF
    (show 0 ≤ (2/δ)*(r n)^2 by positivity) hE hSep g hGr hW
  have hDen : 0 < L*r n := mul_pos hL (hr n)
  have hA : c*M ≤ a := by
    calc
      c*M = κ*M/(3*η) := by dsimp only [c]; ring
      _ = (2*κ*M)/(3*(2*η)) := by field_simp [hη.ne'] <;> ring
      _ ≤ (2*κ*M)/(3*(L*r n)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left h₂.le (by norm_num))
      _ = a := by dsimp only [a]; field_simp [hL.ne',(hr n).ne']; ring
  have hB : b ≤ B := by
    calc
      b = κ+κ*(2*Real.pi*M₀)/(L*r n) := by dsimp only [b]; field_simp [hL.ne',(hr n).ne']; ring
      _ ≤ κ+κ*(2*Real.pi*M₀)/(η/2) := add_le_add_left
        (div_le_div_of_nonneg_left (by positivity) (half_pos hη) h₁.le) _
      _ = B := by dsimp only [B]; field_simp [hη.ne']; ring
  have hExp : Real.exp (b-a) ≤ Real.exp (B-c*M) := Real.exp_le_exp.mpr (sub_le_sub hB hA)
  have hJ : J g = rareCenteredComplexRestriction L f := J.apply_symm_apply _
  have hRes : d.centeredInverse hm A j n f = centeredTorusL2Embedding L
      ((Complex.reCLM.compLpL 2 (volume : Measure (PAMTorus L)))
        (((L^2 : ℝ) : ℂ) • rareTorusRescaling L (R g))) := by
    rw [show d.centeredInverse hm A j n f = centeredTorusL2Embedding L
      ((Complex.reCLM.compLpL 2 (volume : Measure (PAMTorus L)))
        (d.periodInverse hm A j n (rareCenteredComplexRestriction L f))) by
      change centeredTorusL2Embedding L ((Complex.reCLM.compLpL 2 (volume : Measure (PAMTorus L)))
        (d.periodInverse hm A j n (rareTorusComplexify L
          ((centeredTorusL2Embedding L).toContinuousLinearMap.adjoint f)))) = _
      rw [← rareCenteredTorusRestriction_eq_adjoint]
      rfl]
    have hR : d.periodInverse hm A j n (J g) = (((L^2 : ℝ) : ℂ) • rareTorusRescaling L (R g)) := by
      change rareScaledScreenedInverse L m (d.τ j n) hm (d.hτ₀ j n) (A j n) (J g) = _
      rw [rareScaledScreenedInverse_apply]
      have hInv : screenedInverse m (d.τ j n) hm (d.hτ₀ j n) (A j n) = R := by
        dsimp only [R]
        congr 1
        exact (hrEq n).symm
      rw [hInv]
    rw [← hJ,hR]
  have hNorm : L^2*‖restrictedTorusL2 F hF (R g)‖ ≤ C*Real.exp (-c*M) := by
    calc
      _ ≤ L^2*((2/δ)*(r n)^2*Real.exp (b-a)*‖g‖) := mul_le_mul_of_nonneg_left hBound (sq_nonneg _)
      _ = (2/δ)*(d.s j n)*Real.exp (b-a)*‖g‖ := by
        rw [hrEq]
        dsimp only [L,s]
        ring
      _ ≤ (2/δ)*(η^2+1)*Real.exp (B-c*M)*‖f‖ := by gcongr; exact hs.le
      _ = C*Real.exp (-c*M) := by rw [sub_eq_add_neg,Real.exp_add]; dsimp only [C]; ring
  have hTail := rareCentered_rescaling_tail_le L (L^2) (R g) M
  dsimp only at hTail
  rw [hRes]
  refine hTail.trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hNorm 2

theorem centeredInverse_tight_of_supported_source (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω) (j : ℕ)
    (hGap : ∀ᶠ n in atTop, physicalScreeningGapAt m hm
      (Real.sqrt_pos.mpr (d.hτ₀ j n)) δ ((U j n).operator (ω n)))
    (f : EuclideanRealL2) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hf : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ Metric.closedBall 0 M₀ → f x = 0) :
    let A (i n : ℕ) := (U i n).operator (ω n)
    ∀ ε > 0, ∃ M : ℝ, ∀ᶠ n in atTop,
      (∫ x in (Metric.closedBall 0 M)ᶜ, (d.centeredInverse hm A j n f x)^2) < ε^2 := by
  intro A ε hε
  obtain ⟨C,c,hC,hc,hBound⟩ :=
    d.exists_centeredInverse_exp_tail_of_supported_source hm hδ U ω j hGap f hM₀ hf
  have hDecay : Tendsto (fun M : ℝ => C*Real.exp (-c*M)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul C
  obtain ⟨M,hSmall,hM⟩ := ((hDecay.eventually (Iio_mem_nhds hε)).and
    (eventually_ge_atTop (0 : ℝ))).exists
  exact ⟨M,hBound.mono fun n hn ↦ (hn M hM).trans_lt
    (pow_lt_pow_left₀ hSmall (mul_nonneg hC (Real.exp_nonneg _)) (by decide : 2 ≠ 0))⟩

end RareRayleighScales
end FixedMass
