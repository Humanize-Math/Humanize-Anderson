import PaperAlignment.EarlierOn
import Critical.AnnulusFreeGradientTwinSelected

/-! Compact full inverse columns for probe tests at earlier levels. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body Shot Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance earlierProbeShellUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000

local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {a : RealAxis.HeatSymbol} {s δ C d r K : ℝ} {x : UnitTorus}
  {A : Hamiltonian} {f : UV}

theorem earlier_probe_column (p : Stage a A s δ) (hd : 0 < δ) (hr : 0 < r)
    (hC : 0 < C) (hf : ‖f‖ ≤ K)
    (h : ∀ R, Local.Ritz a A s (C*Real.exp (-d*(R/r))) (testing R x) Set.univ f) :
    CompactInput (p.R f) x r (s*(Real.sqrt (C/δ)+|K|/δ)) (d/2) := by
  have hs := p.pos
  constructor
  · refine (p.R.le_opNorm _).trans ((mul_le_mul (p.inverse_bound hd)
      (hf.trans (le_abs_self K)) (norm_nonneg _) (by positivity)).trans ?_)
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hs.le
  intro l hl
  let L := Real.sqrt (C/δ)*Real.exp (-(d/2*l))
  have hL : 0 ≤ L := by unfold L; positivity
  have he : δ*L^2 = C*Real.exp (-d*(l*r/r)) := by
    unfold L
    rw [mul_pow,Real.sq_sqrt (by positivity),←mul_assoc,mul_div_cancel₀ _ hd.ne',sq,
      ←Real.exp_add,mul_div_cancel_right₀ _ hr.ne']
    congr 2
    ring
  have hh := h (l*r)
  rw [←he] at hh
  let u : UnitTorusDomain := ⟨p.R f,p.eqn.inDomain f⟩
  have hv : ∃ v, Screen.Supported v (testing (l*r) x) ∧
      (⟪f,p.R f⟫_ℂ).re ≤ Local.trial a A s f v + δ*L^2*s := by
    rw [← p.attained]
    by_cases hz : 0 < Local.trial a A s f u
    · exact hh u (.of_forall fun _ h' => (h' trivial).elim) hz
    obtain ⟨v,hv,he'⟩ := Local.zero a A s (testing (l*r) x) f
    refine ⟨v,hv,(le_of_not_gt hz).trans ?_⟩
    rw [← he',zero_add]
    positivity
  obtain ⟨g,hg,h₁⟩ := hv
  refine ⟨g,hg,?_⟩
  rw [norm_sub_rev]
  have hg' : ‖(g:UV)-p.R f‖ ≤ s*L := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hs.le hL)
    apply le_of_mul_le_mul_left _ (div_pos hd hs)
    rw [show δ/s*(s*L)^2 = δ*L^2*s by field_simp; ring]
    unfold Local.trial at h₁
    linarith only [h₁,p.square f g]
  unfold L at hg'
  rw [mul_assoc]
  exact hg'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le) hs.le)

end Critical.Shield.Method.Vary.Gauge.Board