import FixedMass.PhysicalRareWeightedKernelReadout
import FixedMass.PhysicalLateStagePrefixBounds

/-! The kernel readout and the tested tensor agree almost surely on
the actual observed prefix of the full candidate product. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3200000 in
theorem rareCentered_prefixPotential_eq_physicalTensor_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α r₀ L τ v : ℝ} [Fact (0 < L)] (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (hr₀ : 0 < r₀) (hτ : 0 < τ) (hAt : τ = cutoffTime r₀ v)
    (ell : ℝ) (U : ScreeningPotentialSection Ω) {N cut : ℕ} (q : Fin N → ScreeningRadius)
    (hcut : cut ≤ N) {f k : C(Coordinates 4, ℝ)}
    (hfc : HasCompactSupport (f : Coordinates 4 → ℝ)) (hkc : HasCompactSupport (k : Coordinates 4 → ℝ))
    (hFs : tsupport (f : Coordinates 4 → ℝ) ⊆ rareCenteredOpenCell L)
    (hKs : tsupport (k : Coordinates 4 → ℝ) ⊆ rareCenteredOpenCell L)
    (u w : EuclideanRealL2) (hu : ⇑u =ᵐ[volume] f) (hw : ⇑w =ᵐ[volume] k) :
    let r := r₀*Real.exp v
    let hr := mul_pos hr₀ (Real.exp_pos v)
    let s := α*cutoffTime r₀ v
    let hs := (mul_pos hα (cutoffTime_pos hr₀ v)).le
    let F (_ : Unit) := rarePhysicalOuterTest L f.continuous hfc hFs
    let G (_ : Unit) := rarePhysicalOuterTest L k.continuous hkc hKs
    let μ := physicalScreeningProductLaw P ell q
    let U' := physicalScreeningOnSchedulePrefix m hm U q hcut
    (∀ p, physicalScreeningGapAt m hm hr δ
      ((physicalScreeningValidOnProduct hm U (q ∘ Fin.castLE hcut)).operator p)) →
    ∀ᵐ p ∂μ,
      ⟪rareCenteredRealize (rareScaledSmoothedPotential L m α τ hm hα.le hτ (U'.operator p)) u,w⟫_ℝ =
      physicalMixedHeatTensorFunctional (fun _ : Unit ↦ 1) F G (fun _ ↦ s) (fun _ ↦ s)
        (fun _ ↦ hs) (fun _ ↦ hs) (ordinaryEffectivePath hm r₀ U'.operator v p) := by
  subst τ
  intro r hr s hs F G μ U' hValid
  have hGap := ae_physicalScreeningOnSchedulePrefix_gapOn_of_valid (P := P) (δ := δ) hm ell U q hcut
    (fun t ↦ r₀*Real.exp t) (fun t ↦ mul_pos hr₀ (Real.exp_pos t)) ({v} : Set ℝ)
    (fun p t ht ↦ by
      obtain rfl : t=v := ht
      exact hValid p)
  filter_upwards [hGap] with p hp
  have hK : cutoffGreenLog m hm r₀ v = cutoffGreen m (cutoffTime r₀ v) hm hτ := by
    exact cutoffGreenPath_of_pos hm hτ
  have hInv := physicalScreeningGapAt_isUnit_cutoffGreenLog hm hδ hr₀ U' p v (hp v (Set.mem_singleton v))
  rw [hK] at hInv
  have hV : ordinaryEffectivePath hm r₀ U'.operator v p =
      effectivePotential (cutoffGreen m (cutoffTime r₀ v) hm hτ) (U'.operator p) := by
    unfold ordinaryEffectivePath
    rw [hK]
  rw [hV]
  exact rareCentered_scaledPotential_first_arg_eq_physical_readout hm hα.le hτ (U'.operator p)
    hfc hkc hFs hKs u w hu hw
    (effectivePotential_inner_symmetric hm hτ hInv (U'.operator_inner_symmetric p))

theorem rarePhysicalOuterTest_congr_period {L R : ℝ} [Fact (0 < L)] [Fact (0 < R)]
    (h : L=R) {f : Coordinates 4 → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hL : tsupport f ⊆ rareCenteredOpenCell L) (hR : tsupport f ⊆ rareCenteredOpenCell R) :
    rarePhysicalOuterTest L hf hfc hL = rarePhysicalOuterTest R hf hfc hR := by
  subst R
  rfl

end FixedMass
