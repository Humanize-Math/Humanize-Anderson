import FixedMass.RarePhysicalOuterPairing
import FixedMass.RareRescaledLowFrequency
import FixedMass.PhysicalRareTestTimes

/-! The countable nonlinear error is tested against the actual scaled
effective potential of the selected inverse. -/

open Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass ComplexConjugate

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem sameTime_physicalMixedHeatTensor_swap {s : ℝ} (hs : 0 ≤ s)
    (F G : Unit → C(UnitTorus, ℝ)) (V : UnitTorusOperator)
    (hSymm : ∀ x y : UnitTorusL2, ⟪V x,y⟫_ℂ = ⟪x,V y⟫_ℂ) :
    physicalMixedHeatTensorFunctional (fun _ : Unit ↦ 1) G F (fun _ ↦ s) (fun _ ↦ s)
      (fun _ ↦ hs) (fun _ ↦ hs) V =
    physicalMixedHeatTensorFunctional (fun _ : Unit ↦ 1) F G (fun _ ↦ s) (fun _ ↦ s)
      (fun _ ↦ hs) (fun _ ↦ hs) V := by
  simp only [physicalMixedHeatTensorFunctional_apply,Fintype.sum_unique,one_mul]
  let x := torusFourierHeat s hs (unitCoarseTestL2 (F ()))
  let y := torusFourierHeat s hs (unitCoarseTestL2 (G ()))
  change (⟪y,V x⟫_ℂ).re = (⟪x,V y⟫_ℂ).re
  rw [← hSymm y x]
  have hc : star (⟪V y,x⟫_ℂ) = ⟪x,V y⟫_ℂ := inner_conj_symm _ _
  simpa only [Complex.star_def,Complex.conj_re] using congrArg Complex.re hc

set_option maxHeartbeats 2600000 in
theorem rareCentered_scaledPotential_first_arg_eq_physical_readout
    {L m α τ : ℝ} [Fact (0 < L)] (hm : 0 < m) (hα : 0 ≤ α) (hτ : 0 < τ)
    (U : UnitTorusOperator) {f k : C(Coordinates 4, ℝ)}
    (hfc : HasCompactSupport (f : Coordinates 4 → ℝ)) (hkc : HasCompactSupport (k : Coordinates 4 → ℝ))
    (hFs : tsupport (f : Coordinates 4 → ℝ) ⊆ rareCenteredOpenCell L)
    (hKs : tsupport (k : Coordinates 4 → ℝ) ⊆ rareCenteredOpenCell L)
    (u v : EuclideanRealL2) (hu : ⇑u =ᵐ[volume] f) (hv : ⇑v =ᵐ[volume] k) :
    let V := effectivePotential (cutoffGreen m τ hm hτ) U
    let s := α*τ
    let hs := mul_nonneg hα hτ.le
    let F (_ : Unit) := rarePhysicalOuterTest L f.continuous hfc hFs
    let G (_ : Unit) := rarePhysicalOuterTest L k.continuous hkc hKs
    (∀ x y : UnitTorusL2, ⟪V x,y⟫_ℂ = ⟪x,V y⟫_ℂ) →
    ⟪rareCenteredRealize (rareScaledSmoothedPotential L m α τ hm hα hτ U) u,v⟫_ℝ =
      physicalMixedHeatTensorFunctional (fun _ : Unit ↦ 1) F G (fun _ ↦ s) (fun _ ↦ s)
        (fun _ ↦ hs) (fun _ ↦ hs) V := by
  intro V s hs F G hSymm
  have h := rareCentered_smoothedPotential_inner_eq_physicalTensor L hs V k f k.continuous f.continuous
    hkc hfc hKs hFs v u hv hu
  calc
    _ = ⟪v,rareCenteredRealize (rareScaledSmoothedPotential L m α τ hm hα hτ U) u⟫_ℝ :=
      real_inner_comm _ _
    _ = physicalMixedHeatTensorFunctional (fun _ : Unit ↦ 1) G F (fun _ ↦ s) (fun _ ↦ s)
        (fun _ ↦ hs) (fun _ ↦ hs) V := by
      simpa only [rareScaledSmoothedPotential,terminalSmoothing_eq_torusFourierHeat] using h
    _ = _ := sameTime_physicalMixedHeatTensor_swap hs F G V hSymm

end FixedMass
