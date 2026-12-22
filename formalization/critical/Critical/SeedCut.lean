import Critical.LayerRun
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A smooth translation-invariant cutoff on the four-dimensional torus

The product metric is a maximum. To avoid a nonsmooth maximum over
coordinates, multiply four one-dimensional cutoffs. The cosine coordinate
has a smooth periodic lift even at a cut point of the circle distance.
-/

noncomputable section
namespace Critical.Seed
open PAM4D FixedMass Set
open scoped FixedMass ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

private def phase (s : ℝ) : ℝ := Real.cos (s*(2*Real.pi))

private theorem phase_anti : StrictAntiOn phase (Icc 0 (1/2)) := by
  have hm (r : ℝ) (hr : r ∈ Icc 0 (1/2)) : r*(2*Real.pi) ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg hr.1 Real.two_pi_pos.le,
      (mul_le_mul_of_nonneg_right hr.2 Real.two_pi_pos.le).trans_eq (by ring)⟩
  intro x hx y hy hxy
  exact Real.strictAntiOn_cos (hm x hx) (hm y hy) (mul_lt_mul_of_pos_right hxy Real.two_pi_pos)

private def profile (t s : ℝ) : ℝ :=
  if Real.sqrt t/10 ≤ 1/2 then
    Real.smoothTransition ((s-phase (Real.sqrt t/10)) /
      (phase (Real.sqrt t/20)-phase (Real.sqrt t/10)))
  else 1

private theorem profile_range (t s : ℝ) : profile t s ∈ Icc (0:ℝ) 1 := by
  unfold profile
  split
  · exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  · exact ⟨zero_le_one,le_rfl⟩

private theorem profile_smooth (t : ℝ) : ContDiff ℝ ∞ (profile t) := by
  by_cases ht : Real.sqrt t/10 ≤ 1/2
  · unfold profile
    simp only [if_pos ht]
    exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  · unfold profile
    simp only [if_neg ht]
    exact contDiff_const

private theorem phase_gap {t : ℝ} (ht : 0 < t) (hu : Real.sqrt t/10 ≤ 1/2) :
    0 < phase (Real.sqrt t/20) - phase (Real.sqrt t/10) := by
  have hp := Real.sqrt_pos.mpr ht
  exact sub_pos.mpr (phase_anti ⟨by positivity,by linarith only [hu]⟩
    ⟨by positivity,hu⟩ (by linarith only [hp]))

/-- Smooth cutoff in both spatial variables at a fixed heat time. -/
def χ (t : ℝ) (z : UnitTorus × UnitTorus) : ℝ :=
  ∏ i : Fin 4, profile t (phase (dist (z.1 i) (z.2 i)))

theorem χ_continuous (t : ℝ) : Continuous (χ t) := by
  unfold χ
  refine continuous_finset_prod _ (fun i _ => ?_)
  exact (profile_smooth t).continuous.comp (Real.continuous_cos.comp
    ((((continuous_apply i).comp continuous_fst).dist
      ((continuous_apply i).comp continuous_snd)).mul continuous_const))

theorem χ_measurable (t : ℝ) : Measurable (χ t) := (χ_continuous t).measurable

theorem χ_range (t : ℝ) (z : UnitTorus × UnitTorus) : χ t z ∈ Icc (0:ℝ) 1 := by
  unfold χ
  exact ⟨Finset.prod_nonneg (fun _ _ => (profile_range _ _).1),
    Finset.prod_le_one (fun _ _ => (profile_range _ _).1) (fun _ _ => (profile_range _ _).2)⟩

theorem χ_inner {t : ℝ} (ht : 0 < t) (x y : UnitTorus)
    (h : dist x y ≤ Real.sqrt t/20) : χ t (x,y) = 1 := by
  unfold χ
  apply Finset.prod_eq_one
  intro i _
  have hi := (dist_le_pi_dist x y i).trans h
  unfold profile
  split
  next hu =>
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ (phase_gap ht hu),one_mul]
    have hb : Real.sqrt t/20 ≤ 1/2 := by linarith only [hu]
    exact sub_le_sub (phase_anti.antitoneOn
      ⟨dist_nonneg,hi.trans hb⟩ ⟨by positivity,hb⟩ hi) le_rfl
  next => rfl

theorem χ_outer {t : ℝ} (ht : 0 < t) (x y : UnitTorus)
    (h : Real.sqrt t/10 ≤ dist x y) : χ t (x,y) = 0 := by
  have hi : ∃ i : Fin 4, Real.sqrt t/10 ≤ dist (x i) (y i) := by
    by_contra! hh
    exact (not_lt_of_ge h) ((dist_pi_lt_iff (by positivity)).mpr hh)
  obtain ⟨i,hi⟩ := hi
  have hb : dist (x i) (y i) ≤ 1/2 := by
    rw [dist_eq_norm]
    simpa only [abs_one] using (AddCircle.norm_le_half_period 1
      (x := x i - y i) one_ne_zero)
  have hu := hi.trans hb
  unfold χ
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [profile,if_pos hu]
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (phase_anti.antitoneOn ⟨by positivity,hu⟩ ⟨dist_nonneg,hb⟩ hi))
    (phase_gap ht hu).le

theorem χ_symmetric (t : ℝ) (x y : UnitTorus) : χ t (x,y) = χ t (y,x) := by
  unfold χ
  apply Finset.prod_congr rfl
  intro i _
  rw [dist_comm]

theorem χ_shift (t : ℝ) (z x y : UnitTorus) : χ t (x-z,y-z) = χ t (x,y) := by
  simp only [χ,Pi.sub_apply,dist_sub_right]

private theorem phase_lift (x y : ℝ) :
    phase (dist (x : AddCircle (1:ℝ)) (y : AddCircle (1:ℝ))) = phase (x-y) := by
  rw [dist_eq_norm,← AddCircle.coe_sub,AddCircle.norm_eq,inv_one,one_mul,mul_one]
  have h (s : ℝ) : phase |s| = phase s := by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_nonpos hs,phase,neg_mul,Real.cos_neg]
      rfl
  rw [h,phase,sub_mul,Real.cos_sub_int_mul_two_pi]
  rfl

/-- Smoothness in all eight real variables of the periodic lift. -/
theorem χ_smooth (t : ℝ) :
    ContDiff ℝ ∞ (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
      χ t (fun i => (z.1 i : AddCircle (1:ℝ)),fun i => (z.2 i : AddCircle (1:ℝ)))) := by
  simp only [χ,phase_lift]
  refine contDiff_prod (fun i _ => ?_)
  exact (profile_smooth t).comp (Real.contDiff_cos.comp
    ((((contDiff_apply ℝ ℝ i).comp contDiff_fst).sub
      ((contDiff_apply ℝ ℝ i).comp contDiff_snd)).mul contDiff_const))

end Critical.Seed

