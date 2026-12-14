import FixedMass.PhysicalNonlinearPrefixTails
import FixedMass.PhysicalNonlinearFrozenRate
import FixedMass.PhysicalJumpMeshRate
import FixedMass.PhysicalNonlinearScheduleGeometry

/-! The one-increment inequalities as statements on the full product
law, with the grid chosen from the endpoints of the physical interval. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem eventually_measure_physicalFrozenNonlinearIntervalTensorTest_rate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c A z₁ strength c₀ J H₀ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁)
    (hstrength : 0 < strength) (hc₀ : 0 < c₀) (hJ : 0 < J) (hH₀ : 0 ≤ H₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
    ∀ {I : Type} [Fintype I] {n ℓ k₀ : ℕ} (h : ℓ ≤ n) (hk₀ : 1 ≤ k₀) (φ : UnitTorusMollifier)
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {B ε r r₀ z a b : ℝ} [Fact (0 < (1 : ℝ)/r)],
      ∀ (hB : 0 ≤ B), 0 < ε → 0 < r → ∀ (hr₀ : 0 < r₀), 0 < z → z ≤ 1 →
      a ≤ b → b-a ≤ Real.log (4/3) →
      let ρ := r₀*Real.exp b
      ρ ≤ r → ρ ≤ 1/2 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 →
      c₀*L^(-(20:ℝ)) ≤ ρ/r → roughThreshold strength L k₀ ≤ z → roughThreshold strength L k₀ ≤ z₁ →
      ∀ (counterterm : ℝ) (q : Fin n → ScreeningRadius),
      let q' := q ∘ Fin.castLE h
      screeningScheduleInputReach q'+ε*φ.radius ≤ H₀*ρ →
      let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let V := physicalScreeningOnProduct m hm U q'
      let ν := physicalScreeningProductLaw P L q'
      (∀ s ∈ Ioc a b, ∀ᵐ p ∂ν, physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos s)) δ (V.operator p)) →
      (∀ s ∈ Ioc a b, ∀ (x : UnitTorus) (t : ℝ), t ∈ Icc (roughThreshold strength L k₀) z₁ →
        ν (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (mul_pos hr₀ (Real.exp_pos s))))
          (r₀*Real.exp s) t (ordinaryEffectivePath hm r₀ V.operator s) x)ᶜ ≤
          ENNReal.ofReal (A*Real.exp (-(c*L*t^2)))) →
      ∀ (d : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ) {H : ℝ}, 0 < H →
      (∀ v ∈ Ioc a b, ∀ x y, ‖physicalResidualTensorTest d f k s t (α*cutoffTime r₀ v) (x,y)‖ ≤
        (H/r^2)*coarsePolynomialWeight r x) →
      let μ := physicalScreeningProductLaw P L q
      let F := physicalFrozenNonlinearIntervalTensorTest hm hr₀ hα (physicalScreeningOnSchedulePrefix m hm U q h) a b d f k s t
      let qRel := ρ/r
      let u := 1+|Real.log qRel|+|Real.log z|
      μ.real {p | C*H*(u^4*((z/Real.sqrt L)*(1+Real.log L)^(2*k₀)+z^2*qRel^2)+z^2*qRel^3) <
        |centeredKernelStatistic μ F p|} ≤ 4*Real.exp (-(J*L*z^2)) := by
  obtain ⟨C,hC,hRate⟩ := eventually_measure_physicalFrozenNonlinearIntervalCellSum_rate (P := P)
    hm hδ hα hα' hc hA hz₁ hstrength hc₀ hJ hH₀
  refine ⟨C,hC,?_⟩
  filter_upwards [hRate] with L hRate'
  intro I _ n ℓ k₀ h hk₀ φ W B ε r r₀ z a b _ hB hε hr hr₀ hz hz₁' hab hLen ρ hρr hHalf hπ hTime
    hLower hz₀ hzUpper counterterm q q' hReach U V ν hGap hTail d f k s t H hH hΨ μ F qRel u
  obtain ⟨N,hN₀,hNlo,hNhi,hGeo⟩ := exists_nonlinear_interval_grid hr₀ hα.le hab hLen hHalf hπ hTime
  have hρ : 0 < ρ := mul_pos hr₀ (Real.exp_pos _)
  have hTimeStep : b-a ≤ 1 := hLen.trans ((Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)).trans (by norm_num))
  let θ (v : ℝ) := α*cutoffTime r₀ v
  let ψ (v : ℝ) := physicalResidualTensorTest d f k s t (θ v)
  have hc : Continuous (cutoffTime r₀) :=
    continuous_iff_continuousAt.2 (fun v ↦ (hasDerivAt_cutoffTime r₀ v).continuousAt)
  have hθ : Measurable θ := hc.measurable.const_mul α
  have hψ : Measurable (fun p : ℝ × (UnitTorus × UnitTorus) ↦ ψ p.1 p.2) :=
    measurable_physicalResidualTensorTest_apply d f k s t θ hθ
  have hTail' := hRate' (N := N) (n := ℓ) (k₀ := k₀) hN₀ hk₀ φ W hB hε hρ hr hr₀ hz hz₁' hρr hab hTimeStep
    hGeo hNlo hNhi hLower hz₀ hzUpper counterterm q' hReach hGap hTail ψ hψ hH hΨ
  let threshold := C*H*(u^4*((z/Real.sqrt L)*(1+Real.log L)^(2*k₀)+z^2*qRel^2)+z^2*qRel^3)
  have hPull := measureReal_physicalFrozenNonlinearIntervalTensorTest_eq_prefix
    (P := P) h hm hr₀ hα U q L a b threshold d f k s t
  change μ.real {p | threshold < |centeredKernelStatistic μ F p|} ≤ _
  rw [hPull]
  exact hTail'

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem eventually_measure_physicalOrdinaryStageJumpTest_rate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α B d strength c₀ J H₀ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (hB : 16 ≤ B) (hd : 0 < d) (hstrength : 0 < strength) (hc₀ : 0 < c₀) (hJ : 0 < J) (hH₀ : 0 ≤ H₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
    ∀ {I : Type} [Fintype I] {n k₀ : ℕ} (hk₀ : 1 ≤ k₀) (φ : UnitTorusMollifier)
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {Binit ε r z : ℝ} [Fact (0 < (1 : ℝ)/r)],
      ∀ (hBinit : 0 ≤ Binit), 0 < ε → 0 < r → 0 < z → z ≤ 1 →
      ∀ (counterterm : ℝ) (q : Fin n → ScreeningRadius) (i : Fin n),
      let q' := physicalStagePrefix q i
      let Q := q' (Fin.last i.val)
      let ρ := Q.radius
      let hρ := Q.radius_pos
      ρ ≤ r → ρ ≤ 1/2 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 →
      c₀*L^(-(20:ℝ)) ≤ ρ/r → roughThreshold strength L k₀ ≤ z →
      screeningScheduleInputReach q'+ε*φ.radius ≤ H₀*ρ →
      Q.width = B*ρ → Q.width ≤ 8 → 0 < Q.delta →
      let U := clampedScreeningInitial hBinit strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let ν := physicalScreeningProductLaw P L q'
      (∀ x, physicalScreeningProductLaw P L (q' ∘ Fin.castSucc)
        {ω | screeningEnergy m hm Q (physicalScreeningOnProduct m hm U (q' ∘ Fin.castSucc)) ω x < 5*Q.delta} ≤
        ENNReal.ofReal (Real.exp (-(d*L)))) →
      (∀ᵐ p ∂ν, physicalScreeningGapAt m hm hρ δ ((physicalScreeningPrefixSection m hm U q').operator p)) →
      (∀ᵐ p ∂ν, physicalScreeningGapAt m hm hρ δ ((physicalScreeningOnProduct m hm U q').operator p)) →
      ∀ (a : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ) {H : ℝ}, 0 < H →
      (∀ x y, ‖physicalResidualTensorTest a f k s t (α*ρ^2) (x,y)‖ ≤ (H/r^2)*coarsePolynomialWeight r x) →
      let μ := physicalScreeningProductLaw P L q
      let F := physicalOrdinaryStageJumpTest hm hα U q i a f k s t
      let qRel := ρ/r
      let u := 1+|Real.log qRel|+|Real.log z|
      μ.real {p | C*H*(u^4*(z/Real.sqrt L+z^2*qRel^2)+z^2*qRel^3) < |centeredKernelStatistic μ F p|} ≤
        4*Real.exp (-(J*L*z^2)) := by
  obtain ⟨C,hC,hRate⟩ := eventually_measure_physicalOrdinaryLastJumpPairing_rate (P := P)
    hm hδ hα hB hd hstrength hc₀ hJ hH₀
  refine ⟨C,hC,?_⟩
  filter_upwards [hRate] with L hRate'
  intro I _ n k₀ hk₀ φ W Binit ε r z _ hBinit hε hr hz hz₁ counterterm q i q' Q ρ hρ
    hρr hHalf hπ hTime hLower hz₀ hReach hWidth hSmall hΔ U ν hRare hGap₀ hGap₁ a f k s t H hH hψ
    μ F qRel u
  letI : Fact (0 < (1 : ℝ)/ρ) := ⟨div_pos zero_lt_one hρ⟩
  have hR : ρ*Real.exp 0 = ρ := by rw [Real.exp_zero,mul_one]
  obtain ⟨N,hN₀,hNlo,hNhi,_⟩ := exists_nonlinear_interval_grid (a := 0) (b := 0) hρ hα.le le_rfl
    (by simpa only [sub_self] using Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4/3))
    (by simpa only [Real.exp_zero,mul_one] using hHalf) (by simpa only [Real.exp_zero,mul_one] using hπ) (by simpa only [Real.exp_zero,mul_one] using hTime)
  rw [hR] at hNlo hNhi
  let ψ := physicalResidualTensorTest a f k s t (α*ρ^2)
  have hTail := hRate' (N := N) (n := i.val) (k₀ := k₀) hN₀ hk₀ φ W hBinit hε hr hz hz₁ counterterm q'
    hρr (hHalf.trans (by norm_num)) hπ hTime hNlo hNhi hLower hz₀ hReach hWidth hSmall hΔ hRare hGap₀ hGap₁ ψ hH hψ
  let threshold := C*H*(u^4*(z/Real.sqrt L+z^2*qRel^2)+z^2*qRel^3)
  have hPull := measureReal_physicalOrdinaryStageJumpTest_eq_prefix
    (P := P) hm hα U q i L threshold a f k s t
  change μ.real {p | threshold < |centeredKernelStatistic μ F p|} ≤ _
  rw [hPull]
  exact hTail

end FixedMass
