import FixedMass.PhysicalOrdinaryRareSelection
import FixedMass.ScreeningGapMeasurability

/-! The selected observation event is measurable in the actual finite
Gaussian–Poisson product, including the screened gap. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 2300000 in
theorem exists_physicalOrdinaryRarePoint_measurable_event
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {m δ α strength c z₀ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (hstrength : 0 < strength) (hz₀ : 0 < z₀)
    (L r z : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hr : ∀ n, 0 < r n) (hz : Tendsto z atTop (𝓝 z₀))
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hSc : ∀ᶠ n in atTop, r n ≤ 1 ∧ 2*Real.pi*r n ≤ 1 ∧ 4*(α*(r n)^2) ≤ 1 ∧
      2*Real.sqrt (2*α) ≤ 1/r n ∧ 0 < z n ∧ roughThreshold strength (L n) k₀ ≤ z n ∧ z n ≤ 1)
    (U : ∀ n, ScreeningPotentialSection (Ω n)) (o : ℕ → UnitTorus) :
    let K (n : ℕ) := cutoffGreen m ((r n)^2) hm (pow_pos (hr n) 2)
    let ht (n : ℕ) := mul_pos hα (sq_pos_of_pos (hr n))
    let V (n : ℕ) (ω : Ω n) := effectivePotential (K n) ((U n).operator ω)
    (∀ n, ∀ᵐ ω ∂(μ n), physicalScreeningGapAt m hm (hr n) δ ((U n).operator ω)) →
    (∀ᶠ n in atTop, Real.exp (-(c*L n*(z n)^2)) ≤ (μ n).real (physicalRoughKernelGood (ht n) (r n) (z n) (V n) (o n))ᶜ) →
    ∃ (θ : ℕ → ℕ) (x y : ℕ → UnitTorus) (E : ∀ n, Set (Ω (θ n))) (D : ℝ),
      StrictMono θ ∧ (∀ n, MeasurableSet (E n)) ∧
      (∀ n, dist (x n) (o (θ n)) ≤ 3*r (θ n)) ∧
      (∀ᶠ n in atTop, dist (x n) (y n)/r (θ n) ≤ D) ∧
      (∀ a > c*z₀^2, ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-(a*L (θ n)))) ≤ μ (θ n) (E n)) ∧
      ∀ n ω, ω ∈ E n →
        physicalScreeningGapAt m hm (hr (θ n)) δ ((U (θ n)).operator ω) ∧
        (1-1/((n:ℝ)+1))*z (θ n) <
          physicalRoughKernelEnvelope (ht (θ n)) (r (θ n)) (V (θ n) ω) (x n) (y n) := by
  intro K ht V hGap hBad
  obtain ⟨θ,x,y,E,D,hθ,hX,hY,hProb,hObs⟩ :=
    exists_physicalOrdinaryRarePoint_varying_measure μ hm hδ hα hstrength hz₀ L r z hL hr hz hk₀ hSc U o hGap hBad
  let G (n : ℕ) := {ω : Ω (θ n) | physicalScreeningGapAt m hm (hr (θ n)) δ ((U (θ n)).operator ω)}
  let F (n : ℕ) (ω : Ω (θ n)) := physicalRoughKernelEnvelope (ht (θ n)) (r (θ n)) (V (θ n) ω) (x n) (y n)
  let a (n : ℕ) := (1-1/((n:ℝ)+1))*z (θ n)
  let E' (n : ℕ) := G n ∩ {ω | a n < F n ω}
  have hE (n : ℕ) : E n ⊆ E' n := fun ω hw ↦ hObs n ω hw
  refine ⟨θ,x,y,E',D,hθ,?_,hX,hY,?_,fun n ω hω ↦ hω⟩
  · intro n
    apply (measurableSet_physicalScreeningGapAt hm (hr (θ n)) (δ := δ) (U (θ n))).inter
    have hV (g : UnitTorusL2) : Measurable (fun ω ↦ V (θ n) ω g) :=
      ((U (θ n)).measurable_effectiveAction m ((r (θ n))^2) hm (pow_pos (hr (θ n)) 2) g).fst
    have hKernel : Measurable (fun ω ↦ physicalHeatSmoothedKernel (ht (θ n)) (V (θ n) ω) (x n,y n)) :=
      (innerSL ℂ (physicalHeatVector (ht (θ n)) (x n))).measurable.comp
        (hV (physicalHeatVector (ht (θ n)) (y n)))
    exact measurableSet_lt measurable_const (measurable_const.mul hKernel.norm)
  · intro a ha
    exact (hProb a ha).mono fun n hn ↦ hn.trans (measure_mono (hE n))

end FixedMass
