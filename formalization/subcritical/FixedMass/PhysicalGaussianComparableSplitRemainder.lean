import FixedMass.PhysicalInitialComparablePointTailFull
import FixedMass.PhysicalNonlinearPointWeightedTail

/-! At a radius comparable to the microscopic one, the actual
Gaussian term and the late point differences give the rough-weight
remainder on the same marked configuration. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem UnitTorusMollifier.exists_eventually_gaussianComparableSplit_remainder_rate
    (φ : UnitTorusMollifier) {m δ α c A J strength S B D H : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hc : 0 < c) (hA : 0 < A) (hJ : 0 < J)
    (hstrength : 0 < strength) (hS : 0 ≤ S) (hB : 0 ≤ B) (hD : 0 ≤ D) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type*} {l : Filter I} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
      (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
      (W : ∀ i, WhiteNoiseLaw (volume : Measure UnitTorus) (P i))
      (ε R z counterterm : I → ℝ) (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i < 1)
      (hR : ∀ i, 0 < R i) (hL : Tendsto (fun i ↦ logCutoff (ε i)) l atTop)
      (hz : Tendsto z l (𝓝[>] (0:ℝ))) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
      (hAC : A*c^2 ≤ 1/8)
      (hSc : ∀ᶠ i in l, let r := c*ε i;
        ε i*(2*(φ.radius+3)) < 1 ∧ |counterterm i| * r^2 ≤ 1/8 ∧
        r ≤ 1 ∧ 2*Real.pi*r ≤ 1 ∧ α*(R i)^2 ≤ 1 ∧ 2*(α*r^2) ≤ 1 ∧
        |counterterm i| * r^2 ≤ S*coupling strength (ε i)^2 ∧ coupling strength (ε i) ≤ 1 ∧
        r ≤ R i ∧ R i ≤ 2*r ∧ 1 ≤ logCutoff (ε i)*(z i)^2 ∧
        roughThreshold strength (logCutoff (ε i)) k₀ ≤ z i)
      (N : I → ℕ) (q : ∀ i, Fin (N i) → ScreeningRadius)
      (V : ∀ i, Ω i × (Fin (N i) → UnitTorusCandidate) → UnitTorusOperator),
      let μ (i : I) := physicalScreeningProductLaw (P i) (logCutoff (ε i)) (q i)
      let U (i : I) := clampedScreeningInitial hA.le strength (ε i) (counterterm i)
        (φ.sample (W i) (ε i)) (φ.measurable_sample (W i) (ε i))
      let r₀ (i : I) := c*ε i
      let hr₀ (i : I) := mul_pos hc (hε i)
      let θ (i : I) := α*(R i)^2
      let hθ (i : I) : 0 < θ i := mul_pos hα (sq_pos_of_pos (hR i))
      let U' (i : I) := physicalScreeningOnSchedulePrefix m hm (U i) (q i) (Nat.zero_le (N i))
      let X (i : I) := ordinaryEffectivePath hm (r₀ i) (U' i).operator 0
      let F (A : ∀ i, Ω i × (Fin (N i) → UnitTorusCandidate) → UnitTorusOperator)
          (i : I) (x y : UnitTorus) (p : Ω i × (Fin (N i) → UnitTorusCandidate)) :=
        (R i)^6*(physicalHeatSmoothedKernel (hθ i) (A i p) (x,y)).re
      let ψ (i : I) (x y : UnitTorus) := diagonalTensorTest (fun _ : Fin 1 ↦ (R i)^6)
        (fun _ ↦ unitTorusRealHeatBump (hθ i) x) (fun _ ↦ unitTorusRealHeatBump (hθ i) y)
      let G (i : I) (x y : UnitTorus) (p : Ω i × (Fin (N i) → UnitTorusCandidate)) :=
        microscopicGaussianPairing φ (W i) (ε i) (coupling strength (ε i)) (ψ i x y) p.1
      (∀ᶠ i in l, ∀ᵐ ω ∂(P i), physicalScreeningGapAt m hm (hr₀ i) δ ((U i).operator ω)) →
      (∀ᶠ i in l, ∀ x y, (μ i).real {p | D*(z i)^2 <
        |centeredKernelStatistic (μ i) (F V i x y) p-centeredKernelStatistic (μ i) (F X i x y) p|} ≤
        H*Real.exp (-(J*logCutoff (ε i)*(z i)^2))) →
      ∀ᶠ i in l, ∀ x y, dist x y/R i ≤ B*(1+|Real.log (z i)|) →
        let w := (1+dist x y/R i)^16
        (μ i).real {p | z i/4 <
          |centeredKernelStatistic (μ i) (fun p ↦ w*F V i x y p) p-w*G i x y p|} ≤
            (2+H)*Real.exp (-(J*logCutoff (ε i)*(z i)^2)) := by
  obtain ⟨C,hC,hInitial⟩ := φ.exists_measure_initialComparablePoint_remainder_full_le
    hm hδ hδsmall hα hc hA hJ hstrength hS
  refine ⟨C,hC,?_⟩
  intro I l Ω _ P _ W ε R z counterterm hε hε₁ hR hL hz k₀ hk₀ hAC hSc N q V μ U r₀ hr₀ θ hθ U' X F ψ G hGap hLate
  letI (i : I) : IsProbabilityMeasure (μ i) := physicalScreeningProductLaw_isProbabilityMeasure (P i) (logCutoff (ε i)) (q i)
  let L (i : I) := logCutoff (ε i)
  let a (i : I) := 2*Real.exp (-(J*L i*(z i)^2))
  let b (i : I) := H*Real.exp (-(J*L i*(z i)^2))
  let u (i : I) := C*(z i)^2
  let v (i : I) := D*(z i)^2
  have hScale := hSc.mono fun _ h ↦ h.2.2.2.2.2.2.2.2.2.2.2
  have hErr : ∀ᶠ i in l, u i+v i ≤ (C+D)*z i*((1+Real.log (L i))^0/Real.sqrt (L i)+
      z i*(1+|Real.log (z i)|)^0) := by
    filter_upwards [hz self_mem_nhdsWithin] with i hi
    have hC' : 0 ≤ C+D := by positivity
    simp only [pow_zero,mul_one,u,v]
    calc
      C*(z i)^2+D*(z i)^2 = (C+D)*z i*z i := by ring
      _ ≤ (C+D)*z i*(1/Real.sqrt (L i)+z i) := by
        rw [mul_add]
        exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg hC' (Set.mem_Ioi.mp hi).le)
          (one_div_nonneg.mpr (Real.sqrt_nonneg (L i))))
  have hEarly : ∀ᶠ i in l, ∀ x y,
      let hτ : 0 < θ i/2 := div_pos (hθ i) (by norm_num)
      let A := physicalMixedHeatTensorFunctional (fun _ : Unit ↦ (R i)^6)
        (fun _ ↦ unitTorusRealHeatBump hτ x) (fun _ ↦ unitTorusRealHeatBump hτ y)
        (fun _ ↦ θ i/2) (fun _ ↦ θ i/2) (fun _ ↦ hτ.le) (fun _ ↦ hτ.le)
      (μ i).real {p | u i < |centeredKernelStatistic (μ i) (A ∘ X i) p-G i x y p|} ≤ a i := by
    filter_upwards [hSc,hGap,hz self_mem_nhdsWithin] with i hi hGap' hz'
    intro x y hτ A
    rcases hi with ⟨hClear,hTerm,hr₁,hπ,hTime,ht0,hTerm',hg,hrR,hR',hzL,_⟩
    have hEq : A ∘ X i = F X i x y := by
      funext ω
      have h := physicalMixedHeatTensorFunctional_pointKernel hτ hτ (R i) x y (X i ω)
      rw [physicalHeatSmoothedKernel_congr_time (add_pos hτ hτ) (hθ i) (by ring) (X i ω) x y] at h
      exact h
    rw [hEq]
    exact hInitial (W i) (hε i) (hε₁ i) hClear hAC hTerm hr₁ hπ hTime ht0 hTerm' hg (hR i) hrR hR'
      hz' hzL (q i) x y hGap'
  have hTail := eventually_measure_physicalWeightedPoint_remainder_le_of_split μ L z R θ hL hz hR hθ
    hB (show 0 ≤ C+D by positivity) hstrength hk₀ hScale 0 0 u v a b hErr X V G hEarly hLate
  filter_upwards [hTail] with i hi
  intro x y hSep w
  exact (hi x y hSep).trans_eq (by dsimp only [a,b,L]; ring)

end FixedMass
