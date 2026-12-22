import Critical.CollarShape
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Four fixed smooth real functions define all cutoffs, including
the partner of the exterior cutoff. Jet constants are uniform. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open scoped ContDiff
namespace Profile
open Real

def angle (x : ℝ) := smoothTransition (x-3)*(Real.pi/2)
def ramp (x : ℝ) := Real.sin (angle x)
def partner (x : ℝ) := Real.cos (angle x)
def band (x : ℝ) := smoothTransition (x-1)*smoothTransition (6-x)
def cap (x : ℝ) := smoothTransition (8-x)

theorem angle_smooth : ContDiff ℝ ∞ angle :=
  (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul contDiff_const

theorem limits (x : ℝ) : angle x ∈ Set.Icc (0:ℝ) (Real.pi/2) :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (by positivity),
    mul_le_of_le_one_left (by positivity) (smoothTransition.le_one _)⟩

theorem outside (x : ℝ) (hx : x < 3) : ramp x = 0 ∧ partner x = 1 := by
  simp [ramp,partner,angle,smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx.le)]

theorem far (x : ℝ) (hx : 4 < x) : ramp x = 1 ∧ partner x = 0 := by
  simp [ramp,partner,angle,smoothTransition.one_of_one_le (by linarith : 1 ≤ x-3)]

theorem lower (x : ℝ) (hx : x < 1) : band x = 0 := by
  rw [band,smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx.le),zero_mul]

theorem upper (x : ℝ) (hx : 6 < x) : band x = 0 := by
  rw [band,smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx.le),mul_zero]

theorem middle (x : ℝ) (hl : 2 ≤ x) (hu : x ≤ 5) : band x = 1 := by
  rw [band,smoothTransition.one_of_one_le (by linarith : 1 ≤ x-1),
    smoothTransition.one_of_one_le (by linarith : 1 ≤ 6-x),one_mul]

theorem full (x : ℝ) (hx : x < 7) : cap x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem endpt (x : ℝ) (hx : 8 < x) : cap x = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx.le)

structure Good (F : ℝ → ℝ) : Prop where
  range : ∀ x, F x ∈ Set.Icc (0:ℝ) 1
  smooth : ContDiff ℝ ∞ F
  left : ∃ a : ℝ, ∀ x < 0, F x = a
  right : ∃ a : ℝ, ∀ x > 9, F x = a

theorem ramp_good : Good ramp := by
  refine ⟨fun x => ⟨Real.sin_nonneg_of_nonneg_of_le_pi (limits x).1
    ((limits x).2.trans (half_le_self Real.pi_pos.le)),Real.sin_le_one _⟩,
    Real.contDiff_sin.comp angle_smooth,⟨0,fun x hx => (outside x (by linarith)).1⟩,
    ⟨1,fun x hx => (far x (by linarith)).1⟩⟩

theorem partner_good : Good partner := by
  refine ⟨fun x => ⟨Real.cos_nonneg_of_mem_Icc ⟨?_,(limits x).2⟩,Real.cos_le_one _⟩,
    Real.contDiff_cos.comp angle_smooth,⟨1,fun x hx => (outside x (by linarith)).2⟩,
    ⟨0,fun x hx => (far x (by linarith)).2⟩⟩
  linarith only [(limits x).1,Real.pi_pos]

theorem band_good : Good band :=
  ⟨fun _ => ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
      mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩,
    (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
      (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)),
    ⟨0,fun x hx => lower x (by linarith)⟩,⟨0,fun x hx => upper x (by linarith)⟩⟩

theorem cap_good : Good cap :=
  ⟨fun _ => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩,
    smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id),
    ⟨1,fun x hx => full x (by linarith)⟩,⟨0,fun x hx => endpt x (by linarith)⟩⟩

theorem Good.bounded {F : ℝ → ℝ} (h : Good F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖deriv F x‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 9)).exists_bound_of_continuousOn
    (h.smooth.continuous_deriv (by simp)).continuousOn
  refine ⟨max 0 B,le_max_left _ _,fun x => ?_⟩
  rcases lt_or_ge x 0 with hx|hx
  · obtain ⟨a,ha⟩ := h.left
    have he : F =ᶠ[𝓝 x] fun _ => a := by
      filter_upwards [gt_mem_nhds hx] with y hy
      exact ha y hy
    rw [he.deriv_eq,deriv_const',norm_zero]
    exact le_max_left _ _
  rcases lt_or_ge 9 x with hy|hy
  · obtain ⟨a,ha⟩ := h.right
    have he : F =ᶠ[𝓝 x] fun _ => a := by
      filter_upwards [lt_mem_nhds hy] with y hy
      exact ha y hy
    rw [he.deriv_eq,deriv_const',norm_zero]
    exact le_max_left _ _
  exact (hB x ⟨hx,hy⟩).trans (le_max_right _ _)

end Profile
end Critical.Collar
