import PaperAlignment.EarlierShell

/-! Shift the time normalizations from frozen probe readings to the
convention used for the old-boundary energy. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedNormUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Board
open Shot.Thermal Shot.Backheat



local notation "H" => UnitTorusL2
variable {r R κ D M E t : ℝ} {x : UnitTorus} {ht : 0 < t} {f g : H}

theorem ShellBill.focus_norm {b u Z : ℝ} (hu : 0 < u) (hb : 0 < b)
    (h : ShellBill ht x r κ (D/(b/u)^2*Z) (D/(b/u)^2*E) f) :
    ShellBill ht x r κ (D/b^2*Z) (D/b^2*E) ((((u^2)⁻¹:ℝ):ℂ) • f) := by
  obtain ⟨g,⟨v,hv,he⟩,hg⟩ := h
  let c : ℂ := (((u^2)⁻¹:ℝ):ℂ)
  have hc : ‖c‖ = (u^2)⁻¹ := by unfold c; rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have he' (M : ℝ) : (u^2)⁻¹ * (D/(b/u)^2*M) = D/b^2*M := by field_simp; ring
  refine ⟨c • g,⟨c • v,?_,by rw [map_smul,he]⟩,?_⟩
  · rw [map_smul,norm_smul,hc]
    exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (he' Z)
  change ‖c • f - c • g‖ ≤ _
  rw [←smul_sub,norm_smul,hc]
  exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq (he' E)

theorem ShellBill.focus_base {b u : ℝ} (hu : 0 < u) (hb : 0 < b)
    (h : ShellBill ht x r κ (D/(b/u)^2) (D/(b/u)^2*E) f) :
    ShellBill ht x r κ (D/b^2) (D/b^2*E) ((((u^2)⁻¹:ℝ):ℂ) • f) := by
  simpa only [mul_one] using ShellBill.focus_norm (ht:=ht) (D:=D) (Z:=1) (E:=E)
    (x:=x) (r:=r) (κ:=κ) (f:=f) hu hb (by rwa [mul_one])

end Gauge.Board
end Critical.Shield.Method.Vary