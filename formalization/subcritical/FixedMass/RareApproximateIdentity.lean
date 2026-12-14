import FixedMass.RareMollifiedWeakEquation
import FixedMass.RareWeightedCauchy
import FixedMass.RareSmoothApproximation

/-! A positive compact smooth approximate identity with its L¹ and L²
contraction estimates in the physical rare coordinates. -/

open ContinuousLinearMap Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped BigOperators Convolution ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 550000
set_option maxRecDepth 3000

def rareMollifierBump (n : ℕ) : ContDiffBump (0 : Coordinates 4) :=
  let r := ((n : ℝ)+1)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  ⟨r/2,r,half_pos hr,half_lt_self hr⟩

def rareMollifier (n : ℕ) : Coordinates 4 → ℝ :=
  (rareMollifierBump n).normed volume

theorem rareMollifier_contDiff (n : ℕ) : ContDiff ℝ ∞ (rareMollifier n) :=
  (rareMollifierBump n).contDiff_normed

theorem rareMollifier_hasCompactSupport (n : ℕ) : HasCompactSupport (rareMollifier n) :=
  (rareMollifierBump n).hasCompactSupport_normed

theorem rareMollifier_nonneg (n : ℕ) (x : Coordinates 4) : 0 ≤ rareMollifier n x :=
  (rareMollifierBump n).nonneg_normed x

theorem rareMollifier_integrable (n : ℕ) : Integrable (rareMollifier n) :=
  (rareMollifierBump n).integrable_normed

theorem rareMollifier_mass (n : ℕ) : (∫ x,rareMollifier n x) = 1 :=
  (rareMollifierBump n).integral_normed

theorem rareMollifier_translated_mass (n : ℕ) (x : Coordinates 4) :
    (∫ y,rareMollifier n (x-y)) = 1 := by
  have h (y : Coordinates 4) : rareMollifier n (x-y) = rareMollifier n (y-x) := by
    rw [← neg_sub y x]
    exact (rareMollifierBump n).normed_neg _
  simp_rw [h]
  rw [integral_sub_right_eq_self,rareMollifier_mass]

theorem rareMollifier_radius_tendsto :
    Tendsto (fun n => (rareMollifierBump n).rOut) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0)
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem rareMollify_ae_tendsto (u : Coordinates 4 → ℝ) (hu : LocallyIntegrable u volume) :
    ∀ᵐ x ∂(volume : Measure (Coordinates 4)), Tendsto (fun n => rareMollify (rareMollifier n) u x)
      atTop (𝓝 (u x)) := by
  have hEq (n : ℕ) : rareMollify (rareMollifier n) u =
      rareMollifier n ⋆[lsmul ℝ ℝ, volume] u := by
    funext x
    rw [convolution_lsmul_swap,rareMollify]
    simp only [smul_eq_mul,mul_comm]
  have hRad : ∀ᶠ n in atTop, (rareMollifierBump n).rOut ≤ 2*(rareMollifierBump n).rIn :=
    .of_forall fun n => by
      change ((n : ℝ)+1)⁻¹ ≤ 2*(((n : ℝ)+1)⁻¹/2)
      linarith
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    rareMollifier_radius_tendsto hRad hu
  exact h.mono fun x hx => hx.congr' (.of_forall fun n => congrArg (· x) (hEq n).symm)

theorem rareMollify_integrable_of_integrable {u : Coordinates 4 → ℝ} (hu : Integrable u) (n : ℕ) :
    Integrable (rareMollify (rareMollifier n) u) := by
  rw [rareMollify_eq_convolution]
  exact hu.integrable_convolution (lsmul ℝ ℝ) (rareMollifier_integrable n)

theorem rareMollify_preserves_integral {u : Coordinates 4 → ℝ} (hu : Integrable u) (n : ℕ) :
    (∫ x,rareMollify (rareMollifier n) u x) = ∫ x,u x := by
  rw [rareMollify_eq_convolution,integral_convolution (lsmul ℝ ℝ) hu (rareMollifier_integrable n),
    rareMollifier_mass,lsmul_apply,smul_eq_mul,mul_one]

theorem integral_norm_rareMollify_le {u : Coordinates 4 → ℝ} (hu : Integrable u) (n : ℕ) :
    (∫ x,‖rareMollify (rareMollifier n) u x‖) ≤ ∫ x,‖u x‖ := by
  rw [← rareMollify_preserves_integral hu.norm n]
  refine integral_mono_ae (rareMollify_integrable_of_integrable hu n).norm
    (rareMollify_integrable_of_integrable hu.norm n) (.of_forall fun x => ?_)
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  change ‖u y*rareMollifier n (x-y)‖ = ‖u y‖*rareMollifier n (x-y)
  rw [norm_mul,Real.norm_of_nonneg (rareMollifier_nonneg _ _)]

theorem rareMollify_integrable_sq_bound (u : EuclideanRealL2) (n : ℕ) :
    Integrable (fun x => (rareMollify (rareMollifier n) u x)^2) ∧
      (∫ x,(rareMollify (rareMollifier n) u x)^2) ≤ ∫ x,(u x)^2 := by
  have hu₂ := rareEuclideanL2_integrable_sq u
  let A (x : Coordinates 4) := rareMollify (rareMollifier n) (fun y => (u y)^2) x
  have hA : Integrable A := rareMollify_integrable_of_integrable hu₂ n
  have hU : LocallyIntegrable (⇑u) volume :=
    ((Lp.memLp u).locallyIntegrable (by norm_num))
  have hBound (x : Coordinates 4) : (rareMollify (rareMollifier n) u x)^2 ≤ A x := by
    let w (y : Coordinates 4) := rareMollifier n (x-y)
    have hw : Integrable w := by
      have h := integral_rareMollify_integrable (rareMollifier_contDiff n).continuous
        (rareMollifier_hasCompactSupport n) (locallyIntegrable_const (1 : ℝ)) x
      simpa only [one_mul,w] using h
    have hwU : Integrable (fun y => (u y)^2*w y) :=
      integral_rareMollify_integrable (rareMollifier_contDiff n).continuous
        (rareMollifier_hasCompactSupport n) hu₂.locallyIntegrable x
    have h := rare_integral_weighted_sq_le (⇑u) w (Lp.memLp u).aestronglyMeasurable hw
      (.of_forall fun y => rareMollifier_nonneg _ _) hwU
    rw [show (∫ y,w y) = 1 from rareMollifier_translated_mass n x,one_mul] at h
    exact h
  have hCont : Continuous (rareMollify (rareMollifier n) u) :=
    (continuousDiff_rareMollify (rareMollifier_contDiff n) (rareMollifier_hasCompactSupport n) hU).continuous
  have hInt : Integrable (fun x => (rareMollify (rareMollifier n) u x)^2) :=
    hA.mono' (hCont.pow 2).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hBound x)
  exact ⟨hInt,(integral_mono_ae hInt hA (.of_forall hBound)).trans_eq (rareMollify_preserves_integral hu₂ n)⟩

def rareMollifierL2 (n : ℕ) (u : EuclideanRealL2) : EuclideanRealL2 :=
  let hU : LocallyIntegrable (⇑u) volume := (Lp.memLp u).locallyIntegrable (by norm_num)
  let hC := continuousDiff_rareMollify (rareMollifier_contDiff n) (rareMollifier_hasCompactSupport n) hU
  ((memLp_two_iff_integrable_sq hC.continuous.aestronglyMeasurable).mpr
    (rareMollify_integrable_sq_bound u n).1).toLp (rareMollify (rareMollifier n) u)

theorem rareMollifierL2_coe (n : ℕ) (u : EuclideanRealL2) :
    ⇑(rareMollifierL2 n u) =ᵐ[(volume : Measure (Coordinates 4))] rareMollify (rareMollifier n) u := by
  unfold rareMollifierL2
  exact MemLp.coeFn_toLp _

theorem rareMollify_memLp_two (n : ℕ) (u : EuclideanRealL2) :
    MemLp (rareMollify (rareMollifier n) u) 2 volume :=
  (Lp.memLp (rareMollifierL2 n u)).ae_eq (rareMollifierL2_coe n u)

theorem rareMollify_toLp_eq (n : ℕ) (u : EuclideanRealL2) :
    (rareMollify_memLp_two n u).toLp (rareMollify (rareMollifier n) u) = rareMollifierL2 n u :=
  Lp.ext ((rareMollify_memLp_two n u).coeFn_toLp.trans (rareMollifierL2_coe n u).symm)

theorem norm_rareMollifierL2_le (n : ℕ) (u : EuclideanRealL2) : ‖rareMollifierL2 n u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← rareL2_integral_sq,← rareL2_integral_sq]
  refine (le_of_eq ?_).trans (rareMollify_integrable_sq_bound u n).2
  apply integral_congr_ae
  filter_upwards [rareMollifierL2_coe n u] with x hx
  rw [hx]

end FixedMass
