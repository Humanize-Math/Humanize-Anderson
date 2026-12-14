import FixedMass.PhysicalMarkedPointJump
import FixedMass.PhysicalHeatKernelMeanMassBound

/-! The genuine marked zero-mode jump is exponentially small. Its
spatial integral cancels the inverse-fourth source normalization. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 3000 in
theorem exists_norm_physicalMarkedZeroMode_jump_le {m δ α B d : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hB : 16 ≤ B) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {n : ℕ} (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius) {L : ℝ},
      1 ≤ L →
      let r := (q (Fin.last n)).radius
      let hr := (q (Fin.last n)).radius_pos
      (q (Fin.last n)).width = B*r → (q (Fin.last n)).width ≤ 8 → 0 < (q (Fin.last n)).delta →
      r ≤ 1/2 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      (∀ x, physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
        {ω | screeningEnergy m hm (q (Fin.last n)) (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc))
          ω x < 5*(q (Fin.last n)).delta} ≤ ENNReal.ofReal (Real.exp (-(d*L)))) →
      let μ := physicalScreeningProductLaw P L q
      let U₀ := physicalScreeningPrefixSection m hm U q
      let U₁ := physicalScreeningOnProduct m hm U q
      (∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hr δ (U₀.operator ω)) →
      (∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hr δ (U₁.operator ω)) →
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let e := torusOperatorMode 1 (0 : Grid 4)
      ‖∫ ω,kernelPair (effectiveMarked K (U₁.operator ω)-effectiveMarked K (U₀.operator ω)) e e ∂μ‖ ≤
        C*Real.exp (-((min (d/2) 1)*L)) := by
  obtain ⟨A,γ,hA,hγ,hMom⟩ := exists_integral_norm_physicalHeatSmoothedKernel_lastJump_pow_le_exp hm hδ hα hB hd
  obtain ⟨C,hC,hMeanMass⟩ := exists_norm_integral_kernelPair_zeroMode_le_of_local_mean hγ
  obtain ⟨D,γ₀,hD,hγ₀,hDecay⟩ := exists_physicalHeatSmoothedMarkedKernel_exponential_decay hm hδ hα
  refine ⟨A*C,mul_nonneg hA hC,?_⟩
  intro Ω _ P _ n U q L hL r hr hWidth hSmall hΔ hrHalf hπ hTime hRare μ U₀ U₁ hGap₀ hGap₁ K e
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  letI : SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  have hr' : 0 < r := hr
  have hr₁ : r ≤ 1 := hrHalf.trans (by norm_num)
  have hRad : r*Real.exp 0 = r := by rw [Real.exp_zero,mul_one]
  obtain ⟨N,hN,hNlo,hNhi,_⟩ := exists_nonlinear_interval_grid (a := 0) (b := 0) hr' hα.le le_rfl
    (by simpa only [sub_self] using Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4/3))
    (by simpa only [hRad] using hrHalf) (by simpa only [hRad] using hπ) (by simpa only [hRad] using hTime)
  rw [hRad] at hNlo hNhi
  let ht := mul_pos hα (sq_pos_of_pos hr)
  let W := Ω × (Fin (n+1) → UnitTorusCandidate)
  let X := UnitTorus × UnitTorus
  let J (S : ScreeningPotentialSection W) (p : W) := effectiveMarked K (S.operator p)
  let V (p : W) := J U₁ p-J U₀ p
  have hJ (S : ScreeningPotentialSection W) (f : UnitTorusL2) : Measurable (fun ω => J S ω f) :=
    (S.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) f).snd.fst
  have hV (f : UnitTorusL2) : Measurable (fun ω => V ω f) := (hJ U₁ f).sub (hJ U₀ f)
  have hEq (ω : W) (z : X) : physicalHeatSmoothedKernel ht (V ω) z =
      physicalHeatSmoothedKernel ht (J U₁ ω) z-physicalHeatSmoothedKernel ht (J U₀ ω) z :=
    physicalHeatSmoothedKernel_sub_operator ht _ _ z.1 z.2
  have hDom : ∀ᵐ ω ∂μ, ∀ z, ‖physicalHeatSmoothedKernel ht (V ω) z‖ ≤ 2*D*r⁻¹^4 := by
    filter_upwards [hGap₀,hGap₁] with ω h₀ h₁
    intro z
    rw [hEq]
    have h₀' := hDecay hr hr₁ hπ hTime U₀ ω h₀ z.1 z.2
    have h₁' := hDecay hr hr₁ hπ hTime U₁ ω h₁ z.1 z.2
    have hE : Real.exp (-γ₀*(dist z.1 z.2/r)) ≤ 1 := Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ₀.le) (div_nonneg dist_nonneg hr.le))
    have h := mul_le_of_le_one_right (show 0 ≤ D*r⁻¹^4 by positivity) hE
    exact ((norm_sub_le _ _).trans (add_le_add (h₁'.trans h) (h₀'.trans h))).trans_eq (by ring)
  let E := Real.exp (-((min (d/2) 1)*L))
  have hLocal (z : X) : (∫ ω,‖physicalHeatSmoothedKernel ht (V ω) z‖ ∂μ) ≤
      (A*E)*r⁻¹^4*Real.exp (-γ*(dist z.1 z.2/r)) := by
    have h := (hMom P hN U q hL hWidth hSmall hΔ hr₁ hπ hTime hNlo hNhi hRare hGap₀ hGap₁
      z.1 z.2 1 zero_lt_one).2.2
    rw [show (A*E)*r⁻¹^4*Real.exp (-γ*(dist z.1 z.2/r)) = A*r⁻¹^4*Real.exp (-γ*(dist z.1 z.2/r))*E by ring]
    simpa only [hEq,E,Nat.cast_one,div_one,pow_one] using h
  change ‖∫ ω,kernelPair (V ω) e e ∂μ‖ ≤ _
  exact (hMeanMass μ ht hr (show 0 ≤ A*E from mul_nonneg hA (Real.exp_nonneg _)) V hV hDom hLocal).trans_eq
    (by change C*(A*E) = (A*C)*E; ring)

end FixedMass
