import PAM4D.Scaling
import PAM4D.AngledHeatPath
import Mathlib.Topology.MetricSpace.Dilation

/-!
# Exact ultraviolet spatial dilation of the Haar torus
-/

open Function MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace PAM4D

variable {L ε : ℝ} [Fact (0 < L)] [Fact (0 < L / ε)]

def torusUVDilation (L ε : ℝ) [hL : Fact (0 < L)] [hU : Fact (0 < L / ε)] :
    PAMTorus (L / ε) ≃ₜ PAMTorus L :=
  Homeomorph.piCongrRight (fun _ : Fin 4 ↦
    AddCircle.homeomorphAddCircle (L / ε) L hU.out.ne' hL.out.ne')

theorem torusUVDilation_apply_projection (hε : 0 < ε) (x : Coordinates 4) :
    torusUVDilation L ε (torusProjection4 (L / ε) x) = torusProjection4 L (ε • x) := by
  have hL : 0 < L := Fact.out
  have h : (L / ε)⁻¹ * L = ε := by field_simp [hL.ne', hε.ne']
  funext i
  change AddCircle.homeomorphAddCircle (L/ε) L _ _ (x i : AddCircle (L/ε)) =
    ((ε * x i : ℝ) : AddCircle L)
  rw [AddCircle.homeomorphAddCircle_apply_mk, h, mul_comm]

theorem torusUVDilation_sub (x y : PAMTorus (L / ε)) :
    torusUVDilation L ε (x-y) = torusUVDilation L ε x - torusUVDilation L ε y := by
  funext i
  exact map_sub (AddCircle.equivAddCircle (L/ε) L (Fact.out : 0 < L/ε).ne' (Fact.out : 0 < L).ne') _ _

@[simp] theorem torusUVDilation_zero :
    torusUVDilation L ε 0 = 0 := by
  funext i
  exact map_zero (AddCircle.equivAddCircle (L/ε) L (Fact.out : 0 < L/ε).ne' (Fact.out : 0 < L).ne')

theorem torusUVDilation_haarIntegral (hε : 0 < ε) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : PAMTorus L → F} (hf : StronglyMeasurable f) :
    (∫ x, f x) = ε ^ 4 • ∫ x : PAMTorus (L/ε), f (torusUVDilation L ε x) := by
  rw [torusIntegral_dilation hε hf]
  have h := torusProjection4_measurePreserving (L/ε)
  have hm : StronglyMeasurable (fun x ↦ f (torusUVDilation L ε x)) :=
    hf.comp_measurable (torusUVDilation L ε).continuous.measurable
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hm.aestronglyMeasurable]
  congr 1
  exact integral_congr_ae (.of_forall fun x ↦ by
    change f (torusProjection4 L (ε • x)) = f (torusUVDilation L ε (torusProjection4 (L/ε) x))
    rw [torusUVDilation_apply_projection hε])

theorem torusUVDilation_measurePreserving (hε : 0 < ε) :
    MeasurePreserving (torusUVDilation L ε)
      (ENNReal.ofReal (ε ^ 4) • (volume : Measure (PAMTorus (L/ε)))) (volume : Measure (PAMTorus L)) := by
  let e := torusUVDilation L ε
  have he : Measurable e := e.continuous.measurable
  refine ⟨he,?_⟩
  ext S hS
  rw [Measure.map_apply he hS, Measure.smul_apply, smul_eq_mul]
  let f : PAMTorus L → ℝ := S.indicator (fun _ ↦ 1)
  have hf : Measurable f := measurable_const.indicator hS
  have h := torusUVDilation_haarIntegral hε hf.stronglyMeasurable
  change (∫ x, f x) = ε ^ 4 * (∫ x, f (e x)) at h
  have hEq : (fun x ↦ f (e x)) = (e ⁻¹' S).indicator (fun _ ↦ (1:ℝ)) := rfl
  rw [hEq, integral_indicator (hS.preimage he), integral_const, smul_eq_mul, mul_one] at h
  rw [show (∫ x, f x) = (volume : Measure (PAMTorus L)).real S by
    unfold f
    rw [integral_indicator hS, integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
    rfl] at h
  apply ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (measure_ne_top _ _) |>.mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simpa only [Measure.real, Measure.restrict_apply_univ] using h.symm

theorem torusUVDilation_heat (hε : 0 < ε) (s : ℝ) (x : PAMTorus (L / ε)) :
    compactTorusHeat4 L (ε ^ 2 * s) (torusUVDilation L ε x) =
      ε⁻¹ ^ 4 * compactTorusHeat4 (L/ε) s x := by
  rw [← torusProjection4_representative (L/ε) x, torusUVDilation_apply_projection hε,
    compactTorusHeat4_projection, compactTorusHeat4_projection]
  have h := periodHeat4Real_dilation (L := L) hε s (torusRepresentative4 (L/ε) x)
  exact h

theorem torusUVDilation_angledHeatPath (hε : 0 < ε) {s : ℝ} (hs : 0 ≤ s)
    (u m : ℂ) (x : PAMTorus (L / ε)) :
    angledHeatPath4 L u m (ε ^ 2 * s) (torusUVDilation L ε x) =
      (ε : ℂ)⁻¹ ^ 2 * angledHeatPath4 (L / ε) u ((ε : ℂ) ^ 2 * m) s x := by
  rw [← torusProjection4_representative (L/ε) x, torusUVDilation_apply_projection hε]
  exact angledHeatPath4_dilation hε hs u m _

theorem torusUVDilation_norm (hε : 0 < ε) (x : PAMTorus (L / ε)) :
    ‖torusUVDilation L ε x‖ = ε * ‖x‖ := by
  have hPeriod : ε * (L / ε) = L := by field_simp [hε.ne']
  have h (i : Fin 4) : ‖torusUVDilation L ε x i‖ = ε * ‖x i‖ := by
    let a := torusRepresentative4 (L/ε) x
    rw [← torusProjection4_representative (L/ε) x, torusUVDilation_apply_projection hε]
    change ‖((ε * a i : ℝ) : AddCircle L)‖ = ε * ‖(a i : AddCircle (L/ε))‖
    have hEq := congrArg (fun p : ℝ ↦ ‖(((ε * a i) : ℝ) : AddCircle p)‖) hPeriod
    exact hEq.symm.trans (by simpa only [abs_of_pos hε] using AddCircle.norm_coe_mul (L/ε) (a i) ε)
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg hε.le (norm_nonneg _))).mpr
    intro i
    rw [h i]
    exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp le_rfl i) hε.le
  · let U := torusUVDilation L ε x
    have hB : 0 ≤ ‖U‖ / ε := div_nonneg (norm_nonneg _) hε.le
    have hC : ‖x‖ ≤ ‖U‖ / ε := by
      apply (pi_norm_le_iff_of_nonneg hB).mpr
      intro i
      apply (le_div_iff₀ hε).mpr
      rw [mul_comm, ← h i]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg U)).mp le_rfl i
    rw [mul_comm]
    exact (le_div_iff₀ hε).mp hC

theorem torusUVDilation_dist (hε : 0 < ε) (x y : PAMTorus (L / ε)) :
    dist (torusUVDilation L ε x) (torusUVDilation L ε y) = ε * dist x y := by
  simp only [dist_eq_norm, ← torusUVDilation_sub, torusUVDilation_norm hε]

end PAM4D
