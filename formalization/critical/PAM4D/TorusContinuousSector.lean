import PAM4D.TorusSectorResolvent
import PAM4D.TorusContinuousMassDerivative

/-!
# Angle-independent continuous Green family and its complex derivative
-/

open Filter Function Metric Set
open scoped ContinuousMap Topology

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "Op" => C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ)

/-- The Green mass domain obtained by rotating a positive heat ray. -/
def torusAngledMassDomain : Set ℂ := {m | ∃ u : ℂ, ‖u‖ = 1 ∧ 0 < u.re ∧ 0 < (m * u).re}

theorem isOpen_torusAngledMassDomain : IsOpen torusAngledMassDomain := by
  rw [isOpen_iff_mem_nhds]
  intro m hm
  obtain ⟨u, hu, huRe, hmu⟩ := hm
  refine Filter.mem_of_superset ((Complex.continuous_re.comp (continuous_id.mul continuous_const)).continuousAt
    (Ioi_mem_nhds hmu)) ?_
  exact fun n hn ↦ ⟨u, hu, huRe, hn⟩

theorem angledConvolutionResolvent4_eq_of_rays {u v m : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (hmu : 0 < (m * u).re)
    (hv : ‖v‖ = 1) (hvRe : 0 < v.re) (hmv : 0 < (m * v).re) :
    angledConvolutionResolvent4 L hu huRe m hmu = angledConvolutionResolvent4 L hv hvRe m hmv := by
  ext f : 1
  apply torusContinuousToL2_injective
  let h (k : Grid 4) := torusFreeDenominator_angled_lower (L := L) hu huRe.le (m := m) k
  rw [torusContinuousToL2_sectorResolvent hu huRe hmu hmu h,
    torusContinuousToL2_sectorResolvent hv hvRe hmv hmu h]

def torusContinuousSectorResolvent (m : ℂ) : Op := by
  classical
  exact if h : m ∈ torusAngledMassDomain then
    angledConvolutionResolvent4 L h.choose_spec.1 h.choose_spec.2.1 m h.choose_spec.2.2
  else 0

theorem torusContinuousSectorResolvent_eq_ray {u m : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (hmu : 0 < (m * u).re) :
    torusContinuousSectorResolvent m = angledConvolutionResolvent4 L hu huRe m hmu := by
  have hm : m ∈ torusAngledMassDomain := ⟨u, hu, huRe, hmu⟩
  unfold torusContinuousSectorResolvent
  rw [dif_pos hm]
  exact angledConvolutionResolvent4_eq_of_rays _ _ _ hu huRe hmu

theorem torusContinuousSectorResolvent_eq_right {m : ℂ} (hm : 0 < m.re) :
    torusContinuousSectorResolvent (L := L) m = torusContinuousMassResolvent m := by
  rw [torusContinuousMassResolvent, dif_pos hm]
  exact torusContinuousSectorResolvent_eq_ray _ _ _

theorem torusContinuousSectorResolvent_sub {m n : ℂ} (hm : m ∈ torusAngledMassDomain)
    (hn : n ∈ torusAngledMassDomain) :
    torusContinuousSectorResolvent (L := L) m - torusContinuousSectorResolvent n =
      (n - m) • (torusContinuousSectorResolvent m * torusContinuousSectorResolvent n) := by
  obtain ⟨u, hu, huRe, hmu⟩ := hm
  obtain ⟨v, hv, hvRe, hnv⟩ := hn
  let h (k : Grid 4) := torusFreeDenominator_angled_lower (L := L) hu huRe.le (m := m) k
  let k (i : Grid 4) := torusFreeDenominator_angled_lower (L := L) hv hvRe.le (m := n) i
  ext f : 1
  apply torusContinuousToL2_injective
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply,
    map_sub, map_smul, torusContinuousSectorResolvent_eq_ray hu huRe hmu,
    torusContinuousSectorResolvent_eq_ray hv hvRe hnv,
    torusContinuousToL2_sectorResolvent hu huRe hmu hmu h,
    torusContinuousToL2_sectorResolvent hv hvRe hnv hnv k]
  exact DFunLike.congr_fun (torusSectorResolvent_sub m n hmu hnv h k) _

theorem torusContinuousSectorResolvent_continuousAt {m : ℂ} (hm : m ∈ torusAngledMassDomain) :
    ContinuousAt (torusContinuousSectorResolvent (L := L)) m := by
  let K := torusContinuousSectorResolvent (L := L)
  let A := ‖K m‖
  have hA : 0 ≤ A := norm_nonneg _
  let r := (2 * (1 + A))⁻¹
  have hr : 0 < r := by positivity
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hLocal : ∀ᶠ n in 𝓝 m, ‖K n - K m‖ ≤ ‖m - n‖ * (2 * A ^ 2) := by
    filter_upwards [isOpen_torusAngledMassDomain.mem_nhds hm, ball_mem_nhds m hr] with n hn hnR
    have hId : K n - K m = (m - n) • (K n * K m) := torusContinuousSectorResolvent_sub hn hm
    have hDiff : ‖K n - K m‖ ≤ ‖m - n‖ * (‖K n‖ * A) := by
      rw [hId]
      exact (ContinuousLinearMap.opNorm_smul_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    have hSmall : ‖m - n‖ * A ≤ 1 / 2 := by
      have hR : ‖m - n‖ ≤ r := by simpa only [mem_ball, dist_eq_norm, norm_sub_rev m n] using hnR.le
      have hp : 0 < 2 * (1 + A) := by linarith
      refine (mul_le_mul_of_nonneg_right hR hA).trans ?_
      rw [show r * A = A / (2 * (1 + A)) by simp only [r, div_eq_mul_inv, mul_comm]]
      exact (div_le_iff₀ hp).mpr (by linarith)
    have hNorm : ‖K n‖ ≤ 2 * A := by
      have hTri := norm_add_le (K n - K m) (K m)
      rw [sub_add_cancel] at hTri
      have hProd := mul_le_mul_of_nonneg_right hSmall (norm_nonneg (K n))
      have h' : ‖m - n‖ * (‖K n‖ * A) ≤ (1 / 2) * ‖K n‖ := by
        simpa only [mul_assoc, mul_comm A ‖K n‖] using hProd
      change ‖K n‖ ≤ ‖K n - K m‖ + A at hTri
      linarith
    refine hDiff.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    calc
      _ ≤ (2 * A) * A := mul_le_mul_of_nonneg_right hNorm hA
      _ = _ := by ring
  have hLim : Tendsto (fun n : ℂ ↦ ‖m - n‖ * (2 * A ^ 2)) (𝓝 m) (𝓝 0) := by
    have hSub : Tendsto (fun n : ℂ ↦ m - n) (𝓝 m) (𝓝 (m - m)) := tendsto_const_nhds.sub tendsto_id
    simpa only [sub_self, norm_zero, zero_mul] using hSub.norm.mul_const (2 * A ^ 2)
  exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hLocal hLim

theorem torusContinuousSectorResolvent_hasDerivAt {m : ℂ} (hm : m ∈ torusAngledMassDomain) :
    HasDerivAt (torusContinuousSectorResolvent (L := L))
      (-(torusContinuousSectorResolvent m * torusContinuousSectorResolvent m)) m := by
  let K := torusContinuousSectorResolvent (L := L)
  refine (hasDerivAt_iff_tendsto_slope (f := K) (f' := -(K m * K m)) (x := m)).mpr ?_
  have hNear : ∀ᶠ n in 𝓝[≠] m, n ∈ torusAngledMassDomain :=
    nhdsWithin_le_nhds (isOpen_torusAngledMassDomain.mem_nhds hm)
  have hK : Tendsto K (𝓝 m) (𝓝 (K m)) := torusContinuousSectorResolvent_continuousAt (L := L) hm
  have hLim : Tendsto (fun n ↦ -(K n * K m)) (𝓝[≠] m) (𝓝 (-(K m * K m))) :=
    ((hK.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds).neg
  refine hLim.congr' ?_
  filter_upwards [hNear, self_mem_nhdsWithin] with n hn hnm
  have hne : n ≠ m := hnm
  rw [slope_def_module, torusContinuousSectorResolvent_sub hn hm, smul_smul]
  have hSign : (n - m)⁻¹ * (m - n) = -1 := by
    rw [show m - n = -(n - m) by ring, mul_neg, inv_mul_cancel₀ (sub_ne_zero.mpr hne)]
  rw [hSign]
  exact (neg_one_smul ℂ (K n * K m)).symm

end PAM4D
