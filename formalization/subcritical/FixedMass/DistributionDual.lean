import FixedMass.DistributionTorus
import FixedMass.QuadraticTightnessTests
import Mathlib.Topology.Algebra.Module.StrongTopology

/-!
# Fourier distributions as continuous linear functionals

The polynomially bounded coefficients act on the rapid test Fréchet space.
On each coefficient box the evaluations converge uniformly on bounded test
sets, giving a continuous map into the strong dual.
-/

open Bornology Filter Function Set
open scoped ENNReal Topology

noncomputable section

namespace FixedMass
namespace FourierDistribution

variable {I : Type*} {w : I → ℝ}

private def asRapidTest (hw : ∀ i, 1 ≤ w i) (u : RapidCoefficientSpace w) : RapidTest w :=
  ⟨u.1 0, fun n ↦ (rapidCoefficient_norm_hasSum u n).summable.congr fun i ↦ by
    rw [u.property n i, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg (zero_le_one.trans (hw i)) _)]⟩

private theorem pair_norm_le (hw : ∀ i, 1 ≤ w i) (a : FourierDistribution w)
    {n M : ℕ} (h : a.coeff ∈ distributionCoefficientBox w (n, M))
    (u : RapidCoefficientSpace w) :
    ‖a.pair (asRapidTest hw u)‖ ≤ (M : ℝ) * rapidCoefficientSeminorm w n u := by
  have hNorm := (rapidCoefficient_norm_hasSum u n).mul_left (M : ℝ)
  have hTerm (i : I) : ‖a.coeff i * u.1 0 i‖ ≤ (M : ℝ) * ‖u.1 n i‖ := by
    rw [u.property n i, norm_mul, norm_mul, Real.norm_of_nonneg
      (pow_nonneg (zero_le_one.trans (hw i)) _), ← mul_assoc, Real.norm_eq_abs (a.coeff i)]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr (h i (mem_univ i))) (norm_nonneg _)
  have hs := Summable.of_nonneg_of_le (fun i ↦ norm_nonneg (a.coeff i * u.1 0 i))
    hTerm hNorm.summable
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hTerm hNorm.summable).trans_eq
    hNorm.tsum_eq)

/-- Polynomial growth defines a continuous functional on rapid tests. Its
codomain carries Mathlib's topology of uniform convergence on bounded sets. -/
def toStrongDual (hw : ∀ i, 1 ≤ w i) (a : FourierDistribution w) :
    RapidCoefficientSpace w →L[ℝ] ℝ := by
  let L : RapidCoefficientSpace w →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ a.pair (asRapidTest hw u)
      map_add' := by
        intro u v
        change (∑' i, a.coeff i * (u.1 0 i + v.1 0 i)) = _
        simp only [mul_add]
        exact (a.pair_summable (asRapidTest hw u)).tsum_add
          (a.pair_summable (asRapidTest hw v))
      map_smul' := by
        intro c u
        change (∑' i, a.coeff i * (c * u.1 0 i)) = c * ∑' i, a.coeff i * u.1 0 i
        simpa only [mul_left_comm (a.coeff _) c] using
          (a.pair_summable (asRapidTest hw u)).tsum_mul_left c }
  refine ⟨L, Seminorm.cont_withSeminorms_normedSpace ℝ (rapidCoefficient_withSeminorms w) L ?_⟩
  obtain ⟨⟨n, M⟩, h⟩ := a.2
  refine ⟨{n}, M, ?_⟩
  rw [Finset.sup_singleton]
  exact fun u ↦ pair_norm_le hw a h u

@[simp]
theorem toStrongDual_apply (hw : ∀ i, 1 ≤ w i) (a : FourierDistribution w)
    (u : RapidCoefficientSpace w) : toStrongDual hw a u = ∑' i, a.coeff i * u.1 0 i := rfl

/-- Summable inverse weights control the tails uniformly on bounded subsets
of the rapid test space. -/
theorem continuous_toStrongDual (hw : ∀ i, 1 ≤ w i) {r : ℕ}
    (hSum : Summable (fun i ↦ (w i ^ r)⁻¹)) :
    Continuous (toStrongDual hw) := by
  refine continuous_iff_forall_box.mpr fun ⟨n, M⟩ ↦ continuous_iff_continuousAt.mpr fun y ↦ ?_
  apply (UniformConvergenceCLM.tendsto_iff_tendstoUniformlyOn (RingHom.id ℝ) ℝ
    {S : Set (RapidCoefficientSpace w) | IsVonNBounded ℝ S}).mpr
  intro S hS
  obtain ⟨C, hC, hCS⟩ :=
    ((rapidCoefficient_withSeminorms w).isVonNBounded_iff_seminorm_bounded.mp hS) (n + r)
  let B := distributionCoefficientBox w (n, M)
  let d (x : B) (i : I) := |y.1 i - x.1 i| * (w i ^ (n + r))⁻¹
  have hWeight (i : I) : 0 < w i := zero_lt_one.trans_le (hw i)
  have hd (x : B) (i : I) : 0 ≤ d x i := mul_nonneg (abs_nonneg _)
    (inv_nonneg.mpr (pow_nonneg (hWeight i).le _))
  have hDom (x : B) (i : I) : ‖d x i‖ ≤ (2 * M : ℝ) * (w i ^ r)⁻¹ := by
    have hDiff : |y.1 i - x.1 i| ≤ (2 * M : ℝ) * w i ^ n := by
      calc
        _ ≤ |y.1 i| + |x.1 i| := abs_sub _ _
        _ ≤ (M : ℝ) * w i ^ n + (M : ℝ) * w i ^ n :=
          add_le_add (abs_le.mpr (y.property i (mem_univ i))) (abs_le.mpr (x.property i (mem_univ i)))
        _ = _ := by ring
    rw [Real.norm_of_nonneg (hd x i)]
    exact (mul_le_mul_of_nonneg_right hDiff (inv_nonneg.mpr
      (pow_nonneg (hWeight i).le _))).trans_eq (by
        rw [pow_add, mul_inv_rev, mul_assoc]
        field_simp [ne_of_gt (hWeight i)]
        ring)
  have hSumD (x : B) : Summable (d x) :=
    Summable.of_norm_bounded _ (hSum.mul_left (2 * M : ℝ)) (hDom x)
  have hContinuity : Continuous (fun x : B ↦ ∑' i, d x i) := by
    refine continuous_tsum (fun i ↦ ?_) (hSum.mul_left (2 * M : ℝ)) fun i x ↦ hDom x i
    exact ((continuous_const.sub ((continuous_apply i).comp continuous_subtype_val)).abs).mul
      continuous_const
  have hZero : (∑' i, d y i) = 0 := by simp [d]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hEvent : ∀ᶠ x : B in 𝓝 y, (∑' i, d x i) < ε / C := by
    exact hContinuity.continuousAt.eventually (Iio_mem_nhds
      (show (∑' i, d y i) < ε / C by rw [hZero]; exact div_pos hε hC))
  filter_upwards [hEvent] with x hx u hu
  have hTerm (i : I) :
      ‖(y.1 i - x.1 i) * u.1 0 i‖ ≤ C * d x i := by
    have hU : ‖u.1 0 i‖ ≤ C * (w i ^ (n + r))⁻¹ := by
      have h := (lp.norm_apply_le_norm (p := (1 : ℝ≥0∞)) (by simp) (u.1 (n + r)) i).trans
        (hCS u hu).le
      rw [u.property (n + r) i, norm_mul, Real.norm_of_nonneg
        (pow_nonneg (hWeight i).le _)] at h
      exact (le_mul_inv_iff₀ (pow_pos (hWeight i) _)).mpr (by rwa [mul_comm])
    rw [norm_mul, Real.norm_eq_abs]
    dsimp only [d]
    calc
      _ ≤ |y.1 i - x.1 i| * (C * (w i ^ (n + r))⁻¹) :=
        mul_le_mul_of_nonneg_left hU (abs_nonneg _)
      _ = _ := by ring
  have hAbs := Summable.of_nonneg_of_le (fun i ↦ norm_nonneg ((y.1 i - x.1 i) * u.1 0 i))
    hTerm ((hSumD x).mul_left C)
  have hy : Summable (fun i ↦ y.1 i * u.1 0 i) :=
    (ofBox (n, M) y).pair_summable (asRapidTest hw u)
  have hx' : Summable (fun i ↦ x.1 i * u.1 0 i) :=
    (ofBox (n, M) x).pair_summable (asRapidTest hw u)
  change dist (toStrongDual hw (ofBox (n, M) y) u)
    (toStrongDual hw (ofBox (n, M) x) u) < ε
  rw [dist_eq_norm, toStrongDual_apply, toStrongDual_apply, coeff_ofBox, coeff_ofBox,
    ← hy.tsum_sub hx']
  simp_rw [← sub_mul]
  calc
    _ ≤ ∑' i, ‖(y.1 i - x.1 i) * u.1 0 i‖ := norm_tsum_le_tsum_norm hAbs
    _ ≤ ∑' i, C * d x i := hAbs.tsum_le_tsum hTerm ((hSumD x).mul_left C)
    _ = C * ∑' i, d x i := (hSumD x).tsum_mul_left C
    _ < ε := by calc
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hx hC
      _ = ε := by field_simp

end FourierDistribution

abbrev UnitTorusStrongNoiseDual := RapidCoefficientSpace unitTorusModeWeight →L[ℝ] ℝ

abbrev UnitTorusStrongKernelDual := RapidCoefficientSpace unitTorusKernelWeight →L[ℝ] ℝ

def unitTorusStrongDistribution (d : UnitTorusJointDistribution) :
    UnitTorusStrongNoiseDual × UnitTorusStrongKernelDual :=
  (FourierDistribution.toStrongDual one_le_unitTorusModeWeight d.1,
   FourierDistribution.toStrongDual one_le_unitTorusKernelWeight d.2.1)

theorem continuous_unitTorusStrongDistribution : Continuous unitTorusStrongDistribution := by
  have hSummable {I : Type} (w : I → ℝ)
      (h : (∑' i, ENNReal.ofReal ((w i ^ 2)⁻¹ ^ 2)) < ∞) :
      Summable (fun i ↦ (w i ^ 4)⁻¹) :=
    (ENNReal.summable_toReal h.ne).congr fun i ↦ by
      rw [ENNReal.toReal_ofReal (sq_nonneg _), inv_pow, ← pow_mul]
  exact ((FourierDistribution.continuous_toStrongDual one_le_unitTorusModeWeight (r := 4)
    (hSummable unitTorusModeWeight unitTorusModeWeight_inverse_sum)).comp continuous_fst).prodMk
    ((FourierDistribution.continuous_toStrongDual one_le_unitTorusKernelWeight (r := 4)
      (hSummable unitTorusKernelWeight unitTorusKernelWeight_inverse_sum)).comp
        (continuous_subtype_val.comp continuous_snd))

end FixedMass
