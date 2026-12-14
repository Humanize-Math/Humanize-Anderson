import FixedMass.RelativeKernelWeightedConvolution
import FixedMass.TorusSpatialReflection
import Mathlib.Analysis.Convolution

/-! Convolution of relative mean profiles, including the split of
exterior heat smoothing equally across two factors. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical Convolution

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local instance relativeKernelAddLeftInvariant (n : ℕ) :
    (volume : Measure (Fin n → UnitTorus)).IsAddLeftInvariant where
  map_add_left_eq_self g := (volume_preserving_pi fun j ↦
    measurePreserving_add_left (volume : Measure UnitTorus) (g j)).map_eq

local instance relativeKernelAddRightInvariant (n : ℕ) :
    (volume : Measure (Fin n → UnitTorus)).IsAddRightInvariant where
  map_add_right_eq_self g := (volume_preserving_pi fun j ↦
    measurePreserving_add_right (volume : Measure UnitTorus) (g j)).map_eq

local instance relativeKernelNegInvariant (n : ℕ) :
    (volume : Measure (Fin n → UnitTorus)).IsNegInvariant where
  neg_eq_self := (volume_preserving_pi fun _ : Fin n ↦ measurePreserving_unitTorus_neg).map_eq

private theorem relativeKernelConvolution_eq_convolution {n : ℕ}
    (F G : (Fin n → UnitTorus) → ℂ) :
    relativeKernelConvolution F G = F ⋆[ContinuousLinearMap.mul ℂ ℂ] G := by
  funext z
  exact (convolution_eq_swap (ContinuousLinearMap.mul ℂ ℂ)).symm

theorem relativeKernelConvolution_comm {n : ℕ} (F G : (Fin n → UnitTorus) → ℂ) :
    relativeKernelConvolution F G = relativeKernelConvolution G F := by
  rw [relativeKernelConvolution_eq_convolution]
  funext z
  exact integral_congr_ae (.of_forall fun y ↦ mul_comm (F y) (G (z-y)))

set_option maxHeartbeats 850000 in
theorem relativeKernelConvolution_assoc {n : ℕ} {F G H : (Fin n → UnitTorus) → ℂ}
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H) :
    relativeKernelConvolution (relativeKernelConvolution F G) H =
      relativeKernelConvolution F (relativeKernelConvolution G H) := by
  simp only [relativeKernelConvolution_eq_convolution]
  funext z
  let Z := Fin n → UnitTorus
  let μ : Measure Z := volume
  let L := ContinuousLinearMap.mul ℂ ℂ
  let A (p : Z × Z) := F p.2*(G (p.1-p.2)*H (z-p.1))
  have hA : Continuous A := (hF.comp continuous_snd).mul
    ((hG.comp (continuous_fst.sub continuous_snd)).mul (hH.comp (continuous_const.sub continuous_fst)))
  have hAm : Measurable A := (hF.measurable.comp measurable_snd).mul
    ((hG.measurable.comp (measurable_fst.sub measurable_snd)).mul (hH.measurable.comp (measurable_const.sub measurable_fst)))
  obtain ⟨B,hB⟩ := (isCompact_range hA.norm).bddAbove
  have hAI : Integrable A (μ.prod μ) :=
    (integrable_const B).mono' hAm.aestronglyMeasurable (.of_forall fun x ↦ hB (mem_range_self x))
  have hEx {f g : Z → ℂ} (hf : Continuous f) (hg : Continuous g) (x : Z) :
      ConvolutionExistsAt f g x L μ :=
    (hf.mul (hg.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact convolution_assoc' L L L L (mul_assoc : ∀ a b c : ℂ, (a*b)*c = a*(b*c))
    (.of_forall (hEx hF hG)) (.of_forall (hEx hG hH)) hAI

set_option maxHeartbeats 850000 in
theorem compactRelativeSmoothing4_convolution_split {n : ℕ} {t : ℝ} (ht : 0 < t)
    {F G H : (Fin n → UnitTorus) → ℂ} (hF : Continuous F) (hG : Continuous G) (hH : Continuous H) :
    compactRelativeSmoothing4 1 (t+t) (relativeKernelConvolution (relativeKernelConvolution F H) G) =
      relativeKernelConvolution
        (relativeKernelConvolution (compactRelativeSmoothing4 1 t F) H)
        (compactRelativeSmoothing4 1 t G) := by
  let P (z : Fin n → UnitTorus) := (compactDiagonalProfile4 1 t z : ℂ)
  have hp : Continuous P := Complex.continuous_ofReal.comp (wilsonCompactDiagonalProfile4_continuous ht)
  have hS : relativeKernelConvolution P P = fun z ↦ (compactDiagonalProfile4 1 (t+t) z : ℂ) :=
    funext (compactDiagonalProfile4_semigroup 1 ht ht)
  change relativeKernelConvolution (fun z ↦ (compactDiagonalProfile4 1 (t+t) z : ℂ))
    (relativeKernelConvolution (relativeKernelConvolution F H) G) =
      relativeKernelConvolution (relativeKernelConvolution (relativeKernelConvolution P F) H)
        (relativeKernelConvolution P G)
  rw [← hS,relativeKernelConvolution_assoc hp hp
    (continuous_relativeKernelConvolution (continuous_relativeKernelConvolution hF hH) hG)]
  rw [← relativeKernelConvolution_assoc hp (continuous_relativeKernelConvolution hF hH) hG]
  rw [← relativeKernelConvolution_assoc hp hF hH]
  rw [relativeKernelConvolution_comm (relativeKernelConvolution (relativeKernelConvolution P F) H) G]
  rw [← relativeKernelConvolution_assoc hp hG
    (continuous_relativeKernelConvolution (continuous_relativeKernelConvolution hp hF) hH)]
  exact relativeKernelConvolution_comm (relativeKernelConvolution P G)
    (relativeKernelConvolution (relativeKernelConvolution P F) H)

end FixedMass
