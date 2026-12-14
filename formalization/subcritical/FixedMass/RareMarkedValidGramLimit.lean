import FixedMass.RareMarkedPhysicalGramLimit
import FixedMass.PhysicalMarkedProjectedProbeData
import FixedMass.RareMarkedProjectedMeanReadout

/-! The selected Gram law uses the actual valid marked prefix to compute
the mean and the raw operator at the selected valid samples. -/

open Filter Function MeasureTheory PAM4D
open scoped FixedMass InnerProductSpace Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance rareMarkedValidGramUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3500 in
theorem tendsto_centeredMarkedGram_of_validPhysical_marked_probes (d : RareRayleighScales)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α B strength μ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hB : 0 ≤ B)
    (φ : UnitTorusMollifier) (WN : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε L C : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (N : ℕ → ℕ → ℕ) (q : ∀ j n, Fin (N j n) → ScreeningRadius)
    (w : ∀ j n, Ω × (Fin (N j n) → UnitTorusCandidate))
    (hw : ∀ j n, validScreeningSample (w j n) = w j n)
    (probe : ℕ → EuclideanRealL2) (hProbe : DenseRange probe) :
    let M (j n : ℕ) := physicalScreeningProductLaw P (L n) (q j n)
    let U₀ n := clampedScreeningInitial hB strength (ε n) (C n)
      (φ.sample WN (ε n)) (φ.measurable_sample WN (ε n))
    let Uv j n := physicalScreeningValidOnProduct hm (U₀ n) (q j n)
    let U j n := physicalScreeningOnProduct m hm (U₀ n) (q j n)
    let A j n := (U j n).operator (w j n)
    let t (j n : ℕ) := α*d.τ j n
    let ht (j n : ℕ) := mul_pos hα (d.hτ₀ j n)
    let J j n p := effectiveMarked (cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)) ((Uv j n).operator p)
    let e := torusOperatorMode 1 (0:Grid 4)
    let c (j n : ℕ) := ∫ p,kernelPair (J j n p) e e ∂(M j n)
    let F (j n : ℕ) (z : UnitTorus × UnitTorus) := ∫ p,physicalHeatSmoothedKernel (ht j n) (J j n p) z ∂(M j n)
    let E (j n : ℕ) := ∫ y : UnitTorus,uvScaledRelativeWeight (Real.sqrt (d.τ j n)) 8 y*
      ‖F j n (0,y)-c j n*(compactTorusHeat4 1 (t j n+t j n) y:ℝ)‖
    let X (j n : ℕ) (u v : EuclideanRealL2) (p : Ω × (Fin (N j n) → UnitTorusCandidate)) :=
      (d.physicalMarkedProbePair hα j n (J j n p) u v).re
    (∀ j n p, physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (d.hτ₀ j n)) δ ((Uv j n).operator p)) →
    (∀ i l, Tendsto (fun p : ℕ × ℕ => X p.1 p.2 (probe i) (probe l) (w p.1 p.2) -
      (∫ s,X p.1 p.2 (probe i) (probe l) s ∂(M p.1 p.2))) rareIteratedLimit (𝓝 0)) →
    Tendsto (fun p : ℕ × ℕ => (c p.1 p.2).re) rareIteratedLimit (𝓝 μ) →
    Tendsto (fun p : ℕ × ℕ => scaledCumulantNorm 0 (Real.sqrt (d.τ p.1 p.2))
      (removeCumulantDiagonal (t p.1 p.2) (physicalRelativeCumulant (M p.1 p.2) (ht p.1 p.2)
        (fun _ : Fin 1 => J p.1 p.2) physicalMeanEndpointOrder))) rareIteratedLimit (𝓝 0) →
    ∀ f k : EuclideanRealL2,
      Tendsto (fun p => ⟪f,d.centeredMarkedGram hm hα A p k⟫_ℝ) rareIteratedLimit (𝓝 (μ*⟪f,k⟫_ℝ)) := by
  intro M U₀ Uv U A t ht J e c F E X hGap hFluct hScalar hProj
  letI (j n : ℕ) : IsProbabilityMeasure (M j n) :=
    physicalScreeningProductLaw_isProbabilityMeasure P (L n) (q j n)
  let S (j n : ℕ) := (U j n).reindex (fun _ : Unit => w j n) measurable_const
  have hA (j n : ℕ) : (S j n).operator () = A j n :=
    (U j n).operator_reindex _ _ _
  have hV (j n : ℕ) : (Uv j n).operator (w j n) = A j n := by
    dsimp only [Uv,A,U]
    rw [physicalScreeningValidOnProduct_operator,hw]
  have hF (j n : ℕ) (p : Ω × (Fin (N j n) → UnitTorusCandidate)) (v : UnitTorusDomain) :
      (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) ((Uv j n).operator p) v⟫_ℂ).re := by
    simpa only [physicalScreeningGapAt,Real.sq_sqrt (d.hτ₀ j n).le] using hGap j n p v
  have hF' (j n : ℕ) (v : UnitTorusDomain) :
      (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) ((S j n).operator ()) v⟫_ℂ).re := by
    rw [hA,← hV]
    exact hF j n (w j n) v
  have hJ (j n : ℕ) : J j n (w j n) =
      effectiveMarked (cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)) ((S j n).operator ()) := by
    dsimp only [J]
    rw [hV,hA]
  have hPacket (j n : ℕ) : ∃ K ≥ 0, (∀ f, Measurable (fun p => J j n p f)) ∧
      (∀ p, ‖J j n p‖ ≤ K) ∧ ∀ a z, F j n (a+z.1,a+z.2) = F j n z :=
    exists_physical_validMarked_projected_probe_data hm (d.hτ₀ j n) (ht j n) (hε n) hB hδ
      φ WN strength (C n) (L n) (q j n) (hF j n)
  choose K hK hMeas hBound hSta using hPacket
  have hProj' : Tendsto (fun p : ℕ × ℕ => E p.1 p.2) rareIteratedLimit (𝓝 0) := by
    refine hProj.congr' (.of_forall fun p => ?_)
    exact scaledCumulantNorm_projected_markedMean_eq_zeroMode (M p.1 p.2) (ht p.1 p.2)
      (J p.1 p.2) (hMeas p.1 p.2) (hBound p.1 p.2) (hSta p.1 p.2)
  have hGram := d.tendsto_centeredMarkedGram_of_physical_projected_mean M hm hδ hα S (fun _ _ => ()) hF'
    J w hMeas K hK hBound hJ probe hProbe hSta hFluct hScalar hProj'
  have hOp : (fun j n => (S j n).operator ()) = A := funext fun j => funext (hA j)
  simpa only [hOp] using hGram

end RareRayleighScales
end FixedMass
