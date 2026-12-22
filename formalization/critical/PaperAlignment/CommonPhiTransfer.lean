import PaperAlignment.CommonPhiDensity

/-! Identification of the Gaussian law by density of torus
characters. The resulting formula also applies after truncation. -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiTransferFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {hG : matrixCube G (1/8)} {σ t n : ℝ}

open Submodule
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
  {p : Y → UnitTorus} {w : Y → ℂ}

private theorem testing_integrable (hw : Integrable w μ) (hp : Measurable p)
    (f : C(UnitTorus,ℂ)) : Integrable (fun y => w y * f (p y)) μ :=
  (hw.norm.mul_const ‖f‖).mono' (hw.aestronglyMeasurable.mul
    (f.continuous.measurable.comp hp).aestronglyMeasurable) (.of_forall fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _))

private def testing (hw : Integrable w μ) (hp : Measurable p) : C(UnitTorus,ℂ) →L[ℂ] ℂ :=
  let L : C(UnitTorus,ℂ) →ₗ[ℂ] ℂ := {
    toFun f := ∫ y, w y * f (p y) ∂μ
    map_add' f g := by
      simp only [ContinuousMap.add_apply,mul_add]
      exact integral_add (testing_integrable hw hp f) (testing_integrable hw hp g)
    map_smul' c f := by
      simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
      simp_rw [mul_left_comm _ c,integral_const_mul] }
  L.mkContinuous (∫ y, ‖w y‖ ∂μ) (fun f => by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_mul_const]
    apply integral_mono (testing_integrable hw hp f).norm (hw.norm.mul_const ‖f‖)
    intro y
    change ‖w y*f (p y)‖ ≤ ‖w y‖*‖f‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _))

theorem transfer (hG : matrixCube G (1/8)) (hσ : 0 < σ) (f : C(UnitTorus,ℂ)) :
    (∫ z, density G σ z * f z) =
      ∫ x, f (-torusProjection4 1 x) ∂(basis hG).law hσ := by
  let μ := (basis hG).law hσ
  have hp : Measurable (fun x : X => -torusProjection4 1 x) := by
    exact (show Continuous (torusProjection4 1) by unfold torusProjection4;fun_prop).neg.measurable
  have hi := (density_continuous hG hσ).integrable_of_hasCompactSupport
    (μ := (volume : Measure UnitTorus)) (HasCompactSupport.of_compactSpace _)
  have hd : Dense (span ℂ (range (torusFourierMonomial (L := 1))) : Set C(UnitTorus,ℂ)) := by
    rw [dense_iff_closure_eq,← Submodule.topologicalClosure_coe,torusFourierMonomial_dense]
    rfl
  have he : testing hi measurable_id = testing (integrable_const (μ:=μ) (1:ℂ)) hp := by
    apply ContinuousLinearMap.ext_on hd
    rintro - ⟨k,rfl⟩
    change (∫ z, density G σ z * torusFourierMonomial (L:=1) k z) =
      ∫ x, 1 * torusFourierMonomial (L:=1) k (-torusProjection4 1 x) ∂μ
    simp_rw [one_mul,projected_mode]
    exact (density_mode hG hσ k).trans ((basis hG).characteristic hσ k).symm
  have h := DFunLike.congr_fun he f
  change (∫ z, density G σ z * f z) = ∫ x, 1 * f (-torusProjection4 1 x) ∂μ at h
  simpa only [one_mul] using h

#print axioms transfer
end Critical.Shield.Prescribed.Phi
