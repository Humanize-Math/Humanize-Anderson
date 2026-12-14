import FixedMass.PhysicalRareTensorStartIdentities
import FixedMass.PhysicalRareChronologicalProbeBudget
import FixedMass.PhysicalInitialTensorAtOne
import FixedMass.PhysicalRareTestTimes

/-! The raw start bound for a single normalized compact probe uses
the genuine initial cutoff and is evaluated on the full sample. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 3500 in
theorem eventually_physicalRareRaw_start_error_of_probe
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c c₀ strength K J B : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hc : 0 < c)
    (hc₀ : 0 < c₀) (hstrength : 0 < strength) (hK : 0 ≤ K) (hJ : 0 < J) (hB : 0 < B)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 < M ∧ ∀ᶠ L : ℝ in atTop,
    ∀ {n N : ℕ} (hN₀ : 0 < N) {ε R C₀ stop : ℝ}
      (hε : 0 < ε) (hR : 0 < R) [Fact (0 < (1 : ℝ)/(c*ε))] [Fact (0 < (1 : ℝ)/R)],
      ε < 1 → logCutoff ε = L →
      ε*(2*(φ.radius+3)) < 1 → B*c^2 ≤ 1/8 → |C₀| * (c*ε)^2 ≤ 1/8 →
      (c*ε)^2*|C₀| ≤ K*(coupling strength ε)^2 →
      let ρ := c*ε
      ρ ≤ R → ρ ≤ 1 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 → ρ/2 ≤ 1/(N:ℝ) → 1/(N:ℝ) ≤ ρ →
      c₀*L^(-(20:ℝ)) ≤ ρ/R → 0 ≤ stop → cutoffTime ρ stop ≤ R^2 →
      ∀ (q : Fin n → ScreeningRadius) {f k : C(Coordinates 4, ℝ)}
        (hfc : HasCompactSupport (f : Coordinates 4 → ℝ)) (hkc : HasCompactSupport (k : Coordinates 4 → ℝ))
        (hFs : tsupport (f : Coordinates 4 → ℝ) ⊆ rareCenteredOpenCell (1/R))
        (hKs : tsupport (k : Coordinates 4 → ℝ) ⊆ rareCenteredOpenCell (1/R)),
      let s := α*cutoffTime ρ stop
      let F (_ : Unit) := rarePhysicalOuterTest (1/R) f.continuous hfc hFs
      let G (_ : Unit) := rarePhysicalOuterTest (1/R) k.continuous hkc hKs
      let hTime : 0 < s := mul_pos hα (cutoffTime_pos (mul_pos hc hε) stop)
      let T := s/R^2
      let hT : 0 < T := div_pos hTime (sq_pos_of_pos hR)
      let f₀ := unitCoarseDilatedHeatProfile (r := R) hT f f.continuous.measurable
        (f.continuous.integrable_of_hasCompactSupport hfc)
      let k₀ := unitCoarseDilatedHeatProfile (r := R) hT k k.continuous.measurable
        (k.continuous.integrable_of_hasCompactSupport hkc)
      let A := rareWeightedProbeNorm f*rareWeightedProbeNorm k
      let X := microscopicGaussianPairing φ W ε (coupling strength ε) ((R⁻¹^2) • (f₀*k₀))
      let U := clampedScreeningInitial hB.le strength ε C₀ (φ.sample W ε) (φ.measurable_sample W ε)
      let μ := physicalScreeningProductLaw P L q
      let U' := physicalScreeningOnSchedulePrefix m hm U q (Nat.zero_le n)
      let Y p := physicalMixedHeatTensorFunctional (fun _ : Unit ↦ A⁻¹) F G (fun _ ↦ s) (fun _ ↦ s)
        (fun _ ↦ hTime.le) (fun _ ↦ hTime.le) (ordinaryEffectivePath hm ρ U'.operator 0 p)
      (∀ᵐ ω ∂P, physicalScreeningGapAt m hm (mul_pos hc hε) δ (U.operator ω)) →
      0 < A →
      let b := ρ/R
      μ.real {p | C*((1+|Real.log b|)^4*(1/Real.sqrt L+b^2)+b^3) <
        |centeredKernelStatistic μ Y p-A⁻¹*X p.1|} ≤ M*Real.exp (-(J*L)) := by
  obtain ⟨H,hH,hBudget⟩ := exists_physicalRare_normalized_probe_budget hα
  obtain ⟨C,M,hC,hM,hStart⟩ := eventually_measure_physicalInitialTensorStart_at_one
    hm hδ hδsmall hα hc hc₀ hstrength hK hJ hB φ W hk₀
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  refine ⟨C*H,M,mul_nonneg hC hH₀.le,hM,?_⟩
  filter_upwards [hStart] with L hStart
  intro n N hN ε R C₀ stop hε hR _ _ hε₁ hLog hClear hSize hTerm hSmall ρ
    hρR hρ₁ hπ hTimeρ hNlow hNhi hLower hStop hObs q f k hfc hkc hFs hKs s F G
    hTime T hT f₀ k₀ A X U μ U' Y hGap hA b
  let w (_ : Unit) := A⁻¹
  let ψ := diagonalTensorTest w (fun _ ↦ unitCoarseResidualHeatTest s (F ()))
    (fun _ ↦ unitCoarseResidualHeatTest s (G ()))
  have hs : α*ρ^2 ≤ s := by
    change α*ρ^2 ≤ α*(ρ^2*Real.exp (2*stop))
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp_iff.2 (by positivity))) hα.le
  obtain ⟨hFlow,hψ⟩ := hBudget hR (mul_pos hc hε) hObs hfc hkc hFs hKs hA
  have hFlow₀ (x y : UnitTorus) : ‖physicalResidualTensorTest w F G (fun _ ↦ s) (fun _ ↦ s) (α*ρ^2) (x,y)‖ ≤
      (H/R^2)*coarsePolynomialWeight R x := by
    have h := hFlow 0 hStop x y
    rwa [rarePhysical_start_cutoffTime] at h
  have h := hStart hN hε hR hε₁ hLog hClear hSize hTerm hSmall hρR hρ₁ hπ hTimeρ hNlow hNhi
    hLower q w F G (fun _ ↦ s) (fun _ ↦ s) (fun _ ↦ hs) (fun _ ↦ hs) hGap hH₀ hψ hFlow₀
  have hScale : R^2*T = s := by dsimp only [T]; field_simp [hR.ne']
  have hPsi (z : Ω) : microscopicGaussianPairing φ W ε (coupling strength ε) ψ z = A⁻¹*X z := by
    have h0 := physicalRareRaw_single_start_eq φ W ε (coupling strength ε) A⁻¹
      hR hT hT f.continuous k.continuous hfc hkc hFs hKs z
    dsimp only at h0
    rw [hScale] at h0
    exact h0
  change μ.real {p | C*H*((1+|Real.log b|)^4*(1/Real.sqrt L+b^2)+b^3) <
    |centeredKernelStatistic μ Y p-microscopicGaussianPairing φ W ε (coupling strength ε) ψ p.1|} ≤
      M*Real.exp (-(J*L)) at h
  simpa only [hPsi] using h

end FixedMass
