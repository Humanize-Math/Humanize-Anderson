import FixedMass.PhysicalMarkedTestedFlowInterval
import FixedMass.PhysicalMarkedTestedFlowClockRate

/-! The marked interval on the actual prefix satisfies the one-step
tested fluctuation estimate used by the rare selection. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalMarkedTestedIntervalRateFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3700000 in
set_option maxRecDepth 3000 in
theorem eventually_measure_physicalMarkedTestedClockIncrement_rate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c A z₁ T c₀ J ℓ₀ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hT : 0 ≤ T) (hc₀ : 0 < c₀) (hJ : 0 < J) (hℓ₀ : 0 ≤ ℓ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {I : Type*} [Fintype I] {n : ℕ}
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {Binit ε r r₀ z₀ a b : ℝ} [Fact (0 < (1 : ℝ)/r)]
      (hBi : 0 ≤ Binit) (hε : 0 < ε) (hr : 0 < r) (hr₀ : 0 < r₀)
      (hz₀ : 0 ≤ z₀) (hz : z₀ ≤ z₁) (hab : a ≤ b) (hSpan : b-a ≤ ℓ₀)
      (strength C₀ : ℝ) (q : Fin n → ScreeningRadius)
      (w : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i),
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBi strength ε C₀ (φ.sample W ε) (φ.measurable_sample W ε)) q
      let ρ (v : ℝ) := r₀*Real.exp v
      let hρ (v : ℝ) := mul_pos hr₀ (Real.exp_pos v)
      let ψ (v : ℝ) := physicalResidualTensorTest w f k s t (α*cutoffTime r₀ v)
      let F := physicalMixedHeatTensorFunctional w f k s t hs ht
      let Jt (v : ℝ) (ω : Ω × (Fin n → UnitTorusCandidate)) := effectiveMarked (cutoffGreenLog m hm r₀ v) (U.operator ω)
      let Z := centeredKernelStatistic μ (fun ω => F (Jt b ω)-F (Jt a ω))
      (∀ v ∈ Icc a b, ρ v ≤ r ∧ ρ v ≤ 1/2 ∧ 2*Real.pi*ρ v ≤ 1 ∧ 4*(α*(ρ v)^2) ≤ 1 ∧
        screeningScheduleInputReach q+ε*φ.radius ≤ T*ρ v) →
      (∀ᵐ ω ∂μ, ∀ v ∈ Icc a b, physicalScreeningGapAt m hm (hρ v) δ (U.operator ω)) →
      (∀ v ∈ Icc a b, ∀ i, α*cutoffTime r₀ v ≤ s i ∧ α*cutoffTime r₀ v ≤ t i) →
      (∀ v ∈ Icc a b, ∀ (x : UnitTorus) (z : ℝ), z ∈ Icc z₀ z₁ →
        μ (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (hρ v))) (ρ v) z
          (effectivePotential (cutoffGreen m ((ρ v)^2) hm (pow_pos (hρ v) 2)) ∘ U.operator) x)ᶜ ≤
          ENNReal.ofReal (A*Real.exp (-(c*L*z^2)))) →
      ∀ {H : ℝ}, 0 < H →
      (∀ v ∈ Icc a b, ∀ x y, ‖ψ v (x,y)‖ ≤ H/r^4*coarsePolynomialWeight r x) →
      let qRel := ρ b/r
      c₀*L^(-(20:ℝ)) ≤ qRel →
      μ.real {ω | C*H*(z₀+(1+|Real.log qRel|)^4*qRel^2+qRel^3) < |Z ω|} ≤ Real.exp (-(J*L)) := by
  obtain ⟨B,γ,D,hB,hγ,hD,hInterval⟩ := exists_measure_physicalMarkedTestedClockIncrement_le (P := P)
    hm hδ hα hα' hc hA hz₁ hT
  obtain ⟨C,hC,hScalar⟩ := exists_eventually_markedClockWindow_rate_parameters hB.le hγ hD hJ hc₀ hℓ₀
  refine ⟨C,hC,?_⟩
  filter_upwards [hScalar,eventually_gt_atTop (0:ℝ)] with L hScalar hL
  intro I _ n φ W Binit ε r r₀ z₀ a b _ hBi hε hr hr₀ hz₀ hz hab hSpan
    strength C₀ q w f k s t hs ht μ U ρ hρ ψ F J' Z hGeo hGap hTimes hRough H hH hψ qRel hLower
  have hUpper : qRel ≤ 1 := (div_le_one hr).2 (hGeo b ⟨hab,le_rfl⟩).1
  obtain ⟨n₀,τ,e,hn,hτ,he,hThreshold,hExceptional⟩ :=
    hScalar hLower hUpper (sub_nonneg.mpr hab) hSpan hz₀ hH
  have h := hInterval φ W hBi hε hr hr₀ hL hz₀ hz hab strength C₀ q w f k s t hs ht
    hGeo hGap hTimes hRough hH hn hτ he hψ
  exact (measureReal_mono (fun _ hz => hThreshold.trans_lt hz)).trans (h.trans hExceptional)

end FixedMass
