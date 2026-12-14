import FixedMass.PhysicalNonlinearPointResmoothing
import FixedMass.PhysicalInitialSlotExpansion
import FixedMass.PhysicalJumpSourceCellMoments
import FixedMass.PhysicalNonlinearScheduleGeometry
import FixedMass.NonlinearDirectMomentTail

/-! Pointwise ordinary jump bounds at comparable radii, with the
actual coupled pre/post screening and the prescribed outer heat time. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_integral_abs_physicalOrdinaryLastJumpPoint_pow_le
    {m δ α B d : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hB : 16 ≤ B) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {n : ℕ} (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius)
      {L R θ : ℝ}, 1 ≤ L → 0 < R →
      let ρ := (q (Fin.last n)).radius
      let hρ := (q (Fin.last n)).radius_pos
      (q (Fin.last n)).width = B*ρ → (q (Fin.last n)).width ≤ 8 → 0 < (q (Fin.last n)).delta →
      R/2 ≤ ρ → ρ ≤ 1/2 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 → ∀ (hOut : α*ρ^2 ≤ θ),
      (∀ x, physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
        {ω | screeningEnergy m hm (q (Fin.last n)) (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)) ω x <
          5*(q (Fin.last n)).delta} ≤ ENNReal.ofReal (Real.exp (-(d*L)))) →
      let μ := physicalScreeningProductLaw P L q
      let U₀ := physicalScreeningPrefixSection m hm U q
      let U₁ := physicalScreeningOnProduct m hm U q
      (∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hρ δ (U₀.operator ω)) →
      (∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hρ δ (U₁.operator ω)) →
      ∀ (x y : UnitTorus) (p : ℕ), 0 < p →
      let hθ : 0 < θ := (mul_pos hα (sq_pos_of_pos hρ)).trans_le hOut
      let Q := physicalOrdinaryLastJumpKernel hm hρ hθ U₀ U₁
      let X ω := R^6*(Q ((x,y),ω)).re
      Integrable (fun ω ↦ |X ω|^p) μ ∧ (∫ ω, |X ω|^p ∂μ) ≤ (C*(p:ℝ)/L)^p := by
  obtain ⟨C,γ,hC,hγ,hMom⟩ := exists_integral_norm_physicalHeatSmoothedKernel_lastJump_pow_le hm hδ hα hB hd
  refine ⟨64*C,by positivity,?_⟩
  intro Ω _ P _ n U q L R θ hL hR ρ hρ hWidth hSmall hΔ hρR hHalf hπ hTime hOut hRare μ U₀ U₁ hGap₀ hGap₁
    x y p hp hθ Q X
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hρ' : 0 < ρ := hρ
  have hRad : ρ*Real.exp 0 = ρ := by rw [Real.exp_zero,mul_one]
  obtain ⟨N,hN₀,hNlo,hNhi,_⟩ := exists_nonlinear_interval_grid (a := 0) (b := 0) hρ' hα.le le_rfl
    (by simpa only [sub_self] using Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4/3))
    (by simpa only [Real.exp_zero,mul_one] using hHalf) (by simpa only [Real.exp_zero,mul_one] using hπ)
    (by simpa only [Real.exp_zero,mul_one] using hTime)
  rw [hRad] at hNlo hNhi
  let ht := mul_pos hα (sq_pos_of_pos hρ)
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  let V (U : ScreeningPotentialSection (Ω × (Fin (n+1) → UnitTorusCandidate))) (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) :=
    effectivePotential K (U.operator ω)
  let D (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) := V U₁ ω-V U₀ ω
  have hV (U : ScreeningPotentialSection (Ω × (Fin (n+1) → UnitTorusCandidate))) (f : UnitTorusL2) :
      Measurable (fun ω ↦ V U ω f) := (U.measurable_effectiveAction m (ρ^2) hm (pow_pos hρ 2) f).fst
  have hD (f : UnitTorusL2) : Measurable (fun ω ↦ D ω f) := by
    change Measurable (fun ω ↦ V U₁ ω f-V U₀ ω f)
    exact (hV U₁ f).sub (hV U₀ f)
  let M := 64*C*(p:ℝ)/L
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hScale : R^6*ρ⁻¹^6 ≤ 64 := by
    have h := (div_le_iff₀ hρ').2 (by linarith only [hρR] : R ≤ 2*ρ)
    norm_num only [div_eq_mul_inv,mul_pow] at h ⊢
    have hP : (R*ρ⁻¹)^6 ≤ (2:ℝ)^6 := pow_le_pow_left₀ (by positivity) h 6
    norm_num only [mul_pow,show (2:ℝ)^6 = 64 by norm_num] at hP
    exact hP
  have hLocal (x y : UnitTorus) :
      Integrable (fun ω ↦ |R^6*(physicalHeatSmoothedKernel ht (D ω) (x,y)).re|^p) μ ∧
        (∫ ω, |R^6*(physicalHeatSmoothedKernel ht (D ω) (x,y)).re|^p ∂μ) ≤ M^p := by
    obtain ⟨hI,hBound⟩ := (hMom P hN₀ U q hL hWidth hSmall hΔ (hHalf.trans (by norm_num)) hπ hTime
      hNlo hNhi hRare hGap₀ hGap₁ x y p hp).1
    let F (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) := physicalHeatSmoothedKernel ht (D ω) (x,y)
    have hF (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) :
        F ω = physicalHeatSmoothedKernel ht (V U₁ ω) (x,y)-physicalHeatSmoothedKernel ht (V U₀ ω) (x,y) :=
      physicalHeatSmoothedKernel_sub_operator ht (V U₁ ω) (V U₀ ω) x y
    have hFm : Measurable F := measurable_kernelPair (A := D) hD
      (physicalHeatVector ht x) (physicalHeatVector ht y)
    have hIF : Integrable (fun ω ↦ ‖F ω‖^p) μ := hI.congr (ae_of_all _ fun ω ↦ by
      change ‖physicalHeatSmoothedKernel ht (V U₁ ω) (x,y) -
        physicalHeatSmoothedKernel ht (V U₀ ω) (x,y)‖^p = ‖F ω‖^p
      rw [hF])
    have hIG : Integrable (fun ω ↦ |R^6*(F ω).re|^p) μ := by
      apply (hIF.const_mul ((R^6)^p)).mono'
      · exact ((Complex.continuous_re.measurable.comp hFm).const_mul _).abs.pow_const p |>.aestronglyMeasurable
      · exact ae_of_all _ fun ω ↦ by
          change ‖|R^6*(F ω).re|^p‖ ≤ (R^6)^p*‖F ω‖^p
          rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _),abs_mul,abs_of_nonneg (by positivity),mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _) (by positivity)
    have hBound' : (∫ ω, ‖F ω‖^p ∂μ) ≤ (C*ρ⁻¹^6*Real.exp (-γ*(dist x y/ρ))*(p:ℝ)/L)^p := by
      simpa only [hF] using hBound
    have hExp : Real.exp (-γ*(dist x y/ρ)) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (div_nonneg dist_nonneg hρ'.le))
    have hCoeff : R^6*(C*ρ⁻¹^6*Real.exp (-γ*(dist x y/ρ))*(p:ℝ)/L) ≤ M := by
      have h := mul_le_mul hScale hExp (Real.exp_nonneg _) (by norm_num : (0:ℝ) ≤ 64)
      calc
        _ = (R^6*ρ⁻¹^6*Real.exp (-γ*(dist x y/ρ)))*(C*(p:ℝ)/L) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right h (show 0 ≤ C*(p:ℝ)/L by positivity)).trans_eq (by dsimp only [M]; ring)
    refine ⟨hIG,?_⟩
    calc
      _ ≤ ∫ ω, (R^6)^p*‖F ω‖^p ∂μ := by
        apply integral_mono hIG
        · exact hIF.const_mul ((R^6)^p)
        · intro ω
          change |R^6*(F ω).re|^p ≤ (R^6)^p*‖F ω‖^p
          rw [abs_mul,abs_of_nonneg (by positivity),mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _) (by positivity)
      _ ≤ (R^6)^p*(C*ρ⁻¹^6*Real.exp (-γ*(dist x y/ρ))*(p:ℝ)/L)^p := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hBound' (by positivity)
      _ ≤ _ := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hCoeff _
  let s := θ-α*ρ^2
  have hs : 0 ≤ s := sub_nonneg.mpr hOut
  have hEq : s+α*ρ^2 = θ := sub_add_cancel _ _
  have hSm := integral_abs_physicalHeatSmoothedKernel_re_resmooth_pow_le hs ht D hD (R^6) x y hM hp hLocal
  have hKernel (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) :
      physicalHeatSmoothedKernel (add_pos_of_nonneg_of_pos hs ht) (D ω) (x,y) = Q ((x,y),ω) := by
    calc
      _ = physicalHeatSmoothedKernel hθ (D ω) (x,y) :=
        physicalHeatSmoothedKernel_congr_time (add_pos_of_nonneg_of_pos hs ht) hθ hEq (D ω) x y
      _ = _ := physicalHeatSmoothedKernel_sub_operator hθ (V U₁ ω) (V U₀ ω) x y
  have hXs : (fun ω ↦ |R^6*(physicalHeatSmoothedKernel (add_pos_of_nonneg_of_pos hs ht) (D ω) (x,y)).re|^p) =
      fun ω ↦ |X ω|^p := funext (fun ω ↦ congrArg (fun z : ℂ ↦ |R^6*z.re|^p) (hKernel ω))
  rw [hXs] at hSm
  exact hSm

end FixedMass
