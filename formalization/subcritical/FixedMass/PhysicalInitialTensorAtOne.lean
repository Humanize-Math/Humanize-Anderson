import FixedMass.PhysicalInitialTensorStartTail
import FixedMass.PhysicalSmallThresholdWeakCutoff

/-! The raw lower-end discrepancy for the z = 1 rare selection. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2900000 in
set_option maxRecDepth 3500 in
theorem eventually_measure_physicalInitialTensorStart_at_one
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c c₀ strength K J B : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hc : 0 < c)
    (hc₀ : 0 < c₀) (hstrength : 0 < strength) (hK : 0 ≤ K) (hJ : 0 < J) (hB : 0 < B)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 < M ∧ ∀ᶠ L : ℝ in atTop,
    ∀ {I : Type} [Fintype I] {n N : ℕ} (hN₀ : 0 < N)
      {ε r C₀ H : ℝ} [Fact (0 < (1 : ℝ)/(c*ε))] [Fact (0 < (1 : ℝ)/r)]
      (hε : 0 < ε) (hr : 0 < r), ε < 1 → logCutoff ε = L →
      ε*(2*(φ.radius+3)) < 1 → B*c^2 ≤ 1/8 → |C₀| * (c*ε)^2 ≤ 1/8 →
      (c*ε)^2*|C₀| ≤ K*(coupling strength ε)^2 →
      let ρ := c*ε
      ρ ≤ r → ρ ≤ 1 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 → ρ/2 ≤ 1/(N:ℝ) → 1/(N:ℝ) ≤ ρ →
      c₀*L^(-(20:ℝ)) ≤ ρ/r →
      ∀ (q : Fin n → ScreeningRadius) (d : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
        (hs : ∀ i, α*ρ^2 ≤ s i) (ht : ∀ i, α*ρ^2 ≤ t i),
      let F := physicalMixedHeatTensorFunctional d f k s t
        (fun i ↦ (mul_pos hα (sq_pos_of_pos (mul_pos hc hε))).le.trans (hs i))
        (fun i ↦ (mul_pos hα (sq_pos_of_pos (mul_pos hc hε))).le.trans (ht i))
      let ψ := diagonalTensorTest d (fun i ↦ unitCoarseResidualHeatTest (s i) (f i))
        (fun i ↦ unitCoarseResidualHeatTest (t i) (k i))
      let G := microscopicGaussianPairing φ W ε (coupling strength ε) ψ
      let U := clampedScreeningInitial hB.le strength ε C₀ (φ.sample W ε) (φ.measurable_sample W ε)
      let μ := physicalScreeningProductLaw P L q
      let U' := physicalScreeningOnSchedulePrefix m hm U q (Nat.zero_le n)
      let Z p := F (ordinaryEffectivePath hm ρ U'.operator 0 p)
      (∀ᵐ ω ∂P, physicalScreeningGapAt m hm (mul_pos hc hε) δ (U.operator ω)) →
      0 < H → (∀ x, |ψ x| ≤ (H/r^2)*coarsePolynomialWeight r x) →
      (∀ x y, ‖physicalResidualTensorTest d f k s t (α*ρ^2) (x,y)‖ ≤
        (H/r^2)*coarsePolynomialWeight r x) →
      let b := ρ/r
      μ.real {p | C*H*((1+|Real.log b|)^4*(1/Real.sqrt L+b^2)+b^3) <
        |centeredKernelStatistic μ Z p-G p.1|} ≤ M*Real.exp (-(J*L)) := by
  obtain ⟨C,M,hC,hM,hStart⟩ := eventually_measure_physicalInitialTensorStart_remainder
    hm hδ hδsmall hα hc hc₀ hstrength hK hJ hB φ W
  refine ⟨C,M,hC,hM,?_⟩
  filter_upwards [hStart,(tendsto_roughThreshold_atTop_zero strength k₀).eventually_le_const
    (show (0:ℝ) < 1 by norm_num)] with L hStart hζ
  intro I _ n N hN ε r C₀ H _ _ hε hr he₁ hLog hClear hSize hTerm hSmall ρ
    hρr hρ₁ hπ hTime hNlow hNhi hLower q d f k s t hs ht F ψ G U μ U' Z hGap hH hψ hTest b
  have h := hStart hk₀ hN hε hr he₁ hLog hClear hSize hTerm hSmall hρr hρ₁ hπ hTime hNlow hNhi
    zero_lt_one le_rfl hLower hζ q d f k s t hs ht hGap hH hψ hTest
  simpa only [one_pow,one_mul,mul_one,Real.log_one,abs_zero,add_zero] using h

end FixedMass
