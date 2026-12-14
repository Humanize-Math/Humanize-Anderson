import FixedMass.PhysicalInitialFarPointTail
import FixedMass.PhysicalInitialPointStationarity

/-! The microscopic start estimate at a noncomparable observation
radius holds for every pair of physical heat points. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem eventually_measure_physicalInitialFarPoint_remainder_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c A J strength S : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4)
    (hα : 0 < α) (hc : 0 < c) (hA : 0 < A) (hJ : 0 < J) (hstrength : 0 < strength)
    (hS : 0 ≤ S) (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) :
    ∃ B M : ℝ, 0 ≤ B ∧ 0 < M ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {ε R z C : ℝ} (hε : 0 < ε) (hR : 0 < R) [Fact (0 < (1:ℝ)/R)],
      ε < 1 → logCutoff ε = L → ε*(2*(φ.radius+3)) < 1 → A*c^2 ≤ 1/8 →
      |C| * (c*ε)^2 ≤ 1/8 → (c*ε)^2*|C| ≤ S*(coupling strength ε)^2 →
      let r := c*ε
      let hr := mul_pos hc hε
      r ≤ R → r ≤ 1/2 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      2*Real.sqrt α ≤ 1/R → α*r^2 ≤ α*R^2/2 →
      0 < z → z ≤ 1 → L^(-(20:ℝ)) ≤ r/R →
      ∀ {k₀ : ℕ}, 1 ≤ k₀ → roughThreshold strength L k₀ ≤ z →
      ∀ {n : ℕ} (q : Fin n → ScreeningRadius),
      let μ := physicalScreeningProductLaw P L q
      let U := clampedScreeningInitial hA.le strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
      let U' := physicalScreeningOnSchedulePrefix m hm U q (Nat.zero_le n)
      let V := ordinaryEffectivePath hm r U'.operator 0
      let hθ : 0 < α*R^2 := mul_pos hα (sq_pos_of_pos hR)
      (∀ᵐ ω ∂P, physicalScreeningGapAt m hm hr δ (U.operator ω)) →
      ∀ x y : UnitTorus,
        let Y p := R^6*(physicalHeatSmoothedKernel hθ (V p) (x,y)).re
        let ψ := diagonalTensorTest (fun _ : Fin 1 ↦ R^6)
          (fun _ ↦ unitTorusRealHeatBump hθ x) (fun _ ↦ unitTorusRealHeatBump hθ y)
        let G (p : Ω × (Fin n → UnitTorusCandidate)) :=
          microscopicGaussianPairing φ W ε (coupling strength ε) ψ p.1
        let u := 1+|Real.log (r/R)|+|Real.log z|
        μ.real {p | B*(u^4*(z/Real.sqrt L+z^2*(r/R)^2)+z^2*(r/R)^3) <
          |centeredKernelStatistic μ Y p-G p|} ≤ M*Real.exp (-(J*L*z^2)) := by
  obtain ⟨B,M,hB,hM,hOrigin⟩ := eventually_measure_physicalInitialFarPoint_remainder_at_origin_le
    hm hδ hδsmall hα hc hA hJ hstrength hS φ W
  refine ⟨B,M,hB,hM,?_⟩
  filter_upwards [hOrigin] with L hOrigin
  intro ε R z C hε hR _ hε₁ hLog hClear hSize hTerm hTerm' r hr hrR hrHalf hπ hTime hPer hHeat
    hz hz₁ hLower k₀ hk₀ hz₀ n q μ U U' V hθ hGap x y Y ψ G u
  have h := measureReal_centered_physicalInitialPoint_sub_gaussian_translate hm hr hθ hA.le hε φ W
    strength C L R q x y (B*(u^4*(z/Real.sqrt L+z^2*(r/R)^2)+z^2*(r/R)^3))
  exact h.trans_le (hOrigin hε hR hε₁ hLog hClear hSize hTerm hTerm' hrR hrHalf hπ hTime
    hPer hHeat hz hz₁ hLower hk₀ hz₀ q hGap (y-x))

end FixedMass
