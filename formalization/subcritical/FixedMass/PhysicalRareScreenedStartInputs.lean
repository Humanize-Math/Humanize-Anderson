import FixedMass.PhysicalOrdinaryRarePrefixReadout
import FixedMass.PhysicalNonlinearPrefix

/-! The screened start is observed on the actual prefix and on its
pullback to the full finite schedule. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
theorem physicalOrdinaryReachedWindow_screenedStart_inputs
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (WN : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m r₀ α ε Bclamp ρ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (hε : 0 < ε)
    (hBclamp : 0 ≤ Bclamp) (hρ : 0 < ρ)
    (strength C L δ a B H rate rareRate A z₀ z₁ T v : ℝ) (hH : 0 ≤ H)
    {N : ℕ} (q : Fin N → ScreeningRadius) (j : ℕ) (hj : j ≤ N)
    (hv : v ∈ Icc ((j:ℝ)*Real.log a) (if j=N then T else ((j+1:ℕ):ℝ)*Real.log a))
    (hRadius : r₀*Real.exp v = ρ) :
    let U₀ := clampedScreeningInitial hBclamp strength ε C (φ.sample WN ε) (φ.measurable_sample WN ε)
    let q₀ := q ∘ Fin.castLE hj
    let μ := physicalScreeningProductLaw P L q
    let ν := physicalScreeningProductLaw P L q₀
    let U := physicalScreeningOnSchedulePrefix m hm U₀ q hj
    let U' := physicalScreeningOnProduct m hm U₀ q₀
    let ht := mul_pos hα (sq_pos_of_pos hρ)
    let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
    let V := effectivePotential K ∘ U'.operator
    PhysicalOrdinaryReachedWindow P hm hr₀ hα L δ a B H (ε*φ.radius) rate rareRate A z₀ z₁ T U₀ q →
    screeningScheduleInputReach q₀+ε*φ.radius ≤ H*ρ ∧
    (∀ᵐ w ∂μ, physicalScreeningGapAt m hm hρ δ (U.operator w)) ∧
    (∀ᵐ w ∂ν, physicalScreeningGapAt m hm hρ δ (U'.operator w)) ∧
    (∀ x z, z ∈ Icc z₀ z₁ → ν (physicalRoughKernelGood ht ρ z V x)ᶜ ≤
      ENNReal.ofReal (A*Real.exp (-(rate*L*z^2)))) := by
  subst ρ
  intro U₀ q₀ μ ν U U' ht K V hWin
  obtain ⟨hGap,hRough,hReach⟩ := physicalOrdinaryReachedWindow_rare_prefix_readout φ WN hm hr₀ hα hε hBclamp
    strength C L δ a B H rate rareRate A z₀ z₁ T hH q j hj v hv hWin
  have hView := measurePreserving_screeningPrefixView P L hj q
  have hFull : ∀ᵐ p ∂μ, physicalScreeningGapAt m hm hρ δ (U.operator p) := by
    filter_upwards [hView.quasiMeasurePreserving.ae hGap] with p hp
    change physicalScreeningGapAt m hm hρ δ
      ((physicalScreeningOnSchedulePrefix m hm U₀ q hj).operator p)
    rw [physicalScreeningOnSchedulePrefix_operator]
    exact hp
  exact ⟨hReach,hFull,hGap,hRough⟩

end FixedMass

