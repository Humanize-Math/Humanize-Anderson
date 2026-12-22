import Critical.AnnulusDirect

noncomputable section
namespace Critical.Shield.Method.Vary.Lens.Annular
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularOuterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
variable {Ω : Type} [MeasurableSpace Ω] {v R : Ω → Operator} {K : ℝ} {a L : Operator}

variable {β Z σ : ℝ} (y : Contact Ω β) (ha : Screen.Near y.a β) (hb : β ≤ 1) (hs : 0 < σ)
    {f : Fourier → ℝ} (hf : RealAxis.Controlled Z f)
local notation "F" => Screen.iso.F (Contact.s y)

private theorem tensorNorm {U V : Operator} {u w : ℝ} (hu : ‖U‖ ≤ u) (hw : ‖V‖ ≤ w) :
    ‖U * V‖ ≤ u*w :=
  (norm_mul_le _ _).trans (mul_le_mul hu hw (norm_nonneg _) ((norm_nonneg _).trans hu))


def raw (s : ℝ) (V : Operator) :=
  -(Screen.iso.F s * (V - Screen.iso.shortGreen s)*Screen.iso.F s)

def out (s σ : ℝ) (V : Operator) :=
  green (principal free - (Complex.I*(σ:ℂ)) • free.G) 0 (raw s V)

def probe (s σ : ℝ) (f : Fourier → ℝ) (V : Operator) := f (image (out s σ V))

theorem den_eq (s σ : ℝ) (p : Triple) :
    denominator (principal free - (Complex.I*(σ:ℂ)) • free.G) 0
      (raw s (terminalGreen s p)) = terminalDamp s σ p := by
  rw [denominator,add_zero,terminalDamp,terminalV,raw]
  abel

theorem out_eq (s σ : ℝ) (p : Triple) :
    out s σ (terminalGreen s p) = terminal s σ p := by rw [out,green,den_eq,terminal]

theorem probe_eq (s σ : ℝ) (f : Fourier → ℝ) (p : Triple) :
    probe s σ f (terminalGreen s p) = pinnedTest s σ f p := by rw [probe,out_eq,pinnedTest]

private theorem raw_smooth (s : ℝ) (u : Operator) : ContDiffAt ℝ 1 (raw s) u :=
  (((contDiffAt_const (c:=Screen.iso.F s)).mul
    (contDiffAt_id.sub contDiffAt_const)).mul contDiffAt_const).neg

include ha hb hs

theorem outer_unit (z : Ω) :
    IsUnit (denominator (principal free - (Complex.I*(σ:ℂ)) • free.G) 0 (raw y.s (y.fixedG z))) := by
  rw [(terminal_spec y z ha hb).2,den_eq]
  exact (terminal_damp y z ha hb hs).1

theorem outer_norm (z : Ω) : ‖out y.s σ (y.fixedG z)‖ ≤ σ⁻¹ := by
  rw [(terminal_spec y z ha hb).2,out_eq,← (terminal_damp y z ha hb hs).2]
  exact (endModel y ha hb).atDamping_norm σ hs z

theorem outer_smooth (z : Ω) : ContDiffAt ℝ 1 (out y.s σ) (y.fixedG z) :=
  (smooth (outer_unit y ha hb hs z)).comp _ (raw_smooth _ _)

theorem outer_gap (z z' : Ω) :
    ‖out y.s σ (y.fixedG z) - out y.s σ (y.fixedG z')‖ ≤
      ((σ⁻¹)^2*(4/y.S)^2)*‖y.fixedG z-y.fixedG z'‖ := by
  have he := gap (outer_unit y ha hb hs z) (outer_unit y ha hb hs z')
  have hd : ‖raw y.s (y.fixedG z')-raw y.s (y.fixedG z)‖ ≤
      4/y.S * ‖y.fixedG z-y.fixedG z'‖ * (4/y.S) := by
    rw [raw,raw,neg_sub_neg,← sub_mul,← mul_sub,sub_sub_sub_cancel_right]
    exact tensorNorm (tensorNorm (factor_norm y) le_rfl) (factor_norm y)
  unfold out
  rw [he]
  refine (tensorNorm (tensorNorm (outer_norm y ha hb hs z) hd)
    (outer_norm y ha hb hs z')).trans_eq ?_
  ring

theorem outer_deriv (z : Ω) (T : Operator) :
    ‖fderiv ℝ (out y.s σ) (y.fixedG z) T‖ ≤ ((σ⁻¹)^2*(4/y.S)^2) * ‖T‖ := by
  let c := y.fixedG z
  have he : Pin.shift c T 0 = c := by simp [Pin.shift]
  have hl : HasDerivAt (fun t => raw y.s (Pin.shift c T t)) (-(F*T*F)) 0 :=
    ((((Pin.shift_deriv c T).sub_const (Screen.iso.shortGreen y.s)).const_mul F).mul_const F).neg
  have hh : HasFDerivAt (out y.s σ) (fderiv ℝ (out y.s σ) (y.fixedG z)) (Pin.shift c T 0) := by
    rw [he];exact ((outer_smooth y ha hb hs z).differentiableAt le_rfl).hasFDerivAt
  have h₀ := outer_unit y ha hb hs z
  have hg := ((smooth h₀).differentiableAt le_rfl).hasFDerivAt
  have hr : HasFDerivAt (green (principal free - (Complex.I*(σ:ℂ)) • free.G) 0)
      (fderiv ℝ (green (principal free - (Complex.I*(σ:ℂ)) • free.G) 0) (raw y.s (y.fixedG z)))
      (raw y.s (Pin.shift c T 0)) := by rw [he];exact hg
  have hq := hr.comp_hasDerivAt 0 hl
  change HasDerivAt (out y.s σ ∘ Pin.shift c T) _ _ at hq
  have hu := (hh.comp_hasDerivAt 0 (Pin.shift_deriv c T)).unique hq
  rw [hu,derivative h₀,norm_neg]
  have hv := tensorNorm (tensorNorm (factor_norm y) (le_refl ‖T‖)) (factor_norm y)
  have hn := (norm_neg (F*T*F)).le.trans hv
  refine (tensorNorm (tensorNorm (outer_norm y ha hb hs z) hn)
    (outer_norm y ha hb hs z)).trans_eq ?_
  ring

end Critical.Shield.Method.Vary.Lens.Annular
