import PaperAlignment.EarlierDriftPair

/-! Scale bookkeeping for the potential part of the decision-probe return. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedRatioUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {A L C δ h γ η α b c B₀ Z : ℝ}

theorem earlier_sprice_ratio (A b δ L C u : ℝ) :
    A^2*ShellPrice δ (L*A/b) (u*C) = ShellPrice δ L C * A^3/(b/u) := by
  unfold ShellPrice
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem earlier_dprice_ratio (A b δ L C D M u : ℝ) :
    A^2*DriftPrice δ (L*A/b) (u*C) (u*D) M = DriftPrice δ L C D M * A^3/(b/u) := by
  unfold DriftPrice TwinPrice ShellPrice
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem earlier_sprice_up (hb : 0 < b) (hu : b ≤ 1) (hD : 0 ≤ D)
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hZ : 0 ≤ Z)
    (hg : ShellBill ht x r κ (D*A^3/b*E) (9*(D*A^3/b)*Z) g) :
    ShellBill ht x r κ (D*A^3/b^2*E) (9*(D*A^3/b^2)*Z) g := by
  have hh := div_le_div_of_nonneg_left (show 0 ≤ D*A^3 by positivity)
    (sq_pos_of_pos hb) (show b^2 ≤ b by nlinarith only [mul_le_mul_of_nonneg_left hu hb.le])
  exact hg.enlarge (mul_le_mul_of_nonneg_right hh hE) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by norm_num)) hZ)

theorem earlier_sprice_base (hb : 0 < b) (hu : b ≤ 1) (hD : 0 ≤ D)
    (hA : 0 ≤ A) (hZ : 0 ≤ Z)
    (hg : ShellBill ht x r κ (D*A^3/b) (9*(D*A^3/b)*Z) g) :
    ShellBill ht x r κ (D*A^3/b^2) (9*(D*A^3/b^2)*Z) g := by
  simpa only [mul_one] using earlier_sprice_up (r:=r) (g:=g) (x:=x) (ht:=ht) (κ:=κ)
    hb hu hD hA zero_le_one hZ (by rwa [mul_one])

end Gauge.Board
end Critical.Shield.Method.Vary