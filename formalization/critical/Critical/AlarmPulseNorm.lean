import Critical.AlarmPulseChart
import Critical.MaskBank

/-! A Euclidean normalization controls the scaling limit. The finite
torus normalization gives a unit upper bound at every cutoff. -/
noncomputable section
namespace Critical.Shield.Alarm.PulseLimit
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 270000

theorem unit_eq (v : Pulse) (w : ℝ) (y : UnitTorus) :
    v.probe w y = ‖v.fixed w y‖⁻¹ • v.fixed w y := by
  have he : (‖v.euclidean v.γ‖⁻¹ * ‖v.raw w‖)⁻¹ * ‖v.euclidean v.γ‖⁻¹ =
      ‖v.raw w‖⁻¹ := by
    rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel₀ (v.euclidean_pos v.time.le).ne',mul_one]
  rw [v.fixed_norm,Pulse.fixed,Pulse.probe,Pulse.normalized,← Complex.coe_smul,
    ← map_smul,smul_smul,← Complex.ofReal_mul,he]

def chosen (v : Pulse) (unit : Bool) (w : ℝ) (y : UnitTorus) :=
  if unit then v.probe w y else v.fixed w y

theorem chosen_real (v : Pulse) (unit : Bool) (w : ℝ) (y : UnitTorus) :
    unitTorusL2Conjugation (chosen v unit w y) = chosen v unit w y := by
  cases unit
  · exact fixed_real v y w
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe (v.probe w y),v.real w y] with x hx hy
  exact hx.trans (Complex.conj_eq_iff_im.mpr hy)

theorem chosen_limit (v : Pulse) (unit : Bool) (a : ℕ → Window) (y : ℕ → UnitTorus)
    {f : EuclideanRealL2} (hf : ‖f‖ = 1)
    (h : Tendsto (fun n => (a n).view (v.fixed (Real.sqrt (a n).t) (y n))) atTop (𝓝 f)) :
    Tendsto (fun n => (a n).view (chosen v unit (Real.sqrt (a n).t) (y n))) atTop (𝓝 f) := by
  cases unit
  · exact h
  have ht := h.norm
  rw [hf] at ht
  have hu := (ht.inv₀ one_ne_zero).smul h
  rw [inv_one,one_smul] at hu
  refine hu.congr' (.of_forall fun n => ?_)
  have he : ‖(a n).view (v.fixed (Real.sqrt (a n).t) (y n))‖ =
      ‖v.fixed (Real.sqrt (a n).t) (y n)‖ :=
    @chart_norm_eq _ _ ⟨(a n).lpos⟩ _ (fixed_real v _ _)
  change ‖(a n).view (v.fixed (Real.sqrt (a n).t) (y n))‖⁻¹ •
    (a n).view (v.fixed (Real.sqrt (a n).t) (y n)) =
    (a n).view (v.probe (Real.sqrt (a n).t) (y n))
  rw [unit_eq,map_smul,he]

end Critical.Shield.Alarm.PulseLimit
