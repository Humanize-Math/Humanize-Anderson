import PaperAlignment.EarlierPatch

/-! Weighted cost of one shell with a distance gain when the operator vanishes locally. -/


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Shot Shot.Thermal Shot.Backheat



local notation "H" => UnitTorusL2
variable {r R κ D M E t : ℝ} {x : UnitTorus} {ht : 0 < t} {f g : H}


local notation "Op" => UnitTorusOperator
variable {A L C δ h l : ℝ} {T : Op}

def ShellGain (δ h : ℝ) := Real.exp (-(δ/2*h))
def ShellPrice (δ L C : ℝ) := 2*L*C*Real.exp δ

theorem shell_price {u : H} (hl : 1 ≤ l) (hk : 0 ≤ κ) (hk' : 34*κ ≤ δ)
    (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hu : ‖u‖ ≤ 2*C*Real.exp (-(δ*(l-1)))) (hh : h ≤ l) :
    Real.exp (17*κ*l)*(L*‖u‖) ≤ ShellPrice δ L C * ShellGain δ h := by
  have hd : 0 ≤ δ := by linarith only [hk,hk']
  have he : 17*κ*l + -(δ*(l-1)) ≤ δ + -(δ/2*h) := by
    linarith only [mul_le_mul_of_nonneg_right hk' (show 0 ≤ l by linarith),mul_le_mul_of_nonneg_left hh hd]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hL) (Real.exp_pos _).le).trans ?_
  unfold ShellPrice ShellGain
  calc
    _ = 2*L*C*Real.exp (17*κ*l + -(δ*(l-1))) := by rw [Real.exp_add]; ring
    _ ≤ 2*L*C*Real.exp (δ + -(δ/2*h)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

theorem PatchLeg.step (hp : PatchLeg ht x r A L T) (hr : 0 < r) (hr' : r ≤ 1)
    (hk : 0 ≤ κ) (hk' : 34*κ ≤ δ) (hC : 0 ≤ C)
    (hz : 0 < h → ∀ u : UnitTorusDomain, Screen.Supported u (testing (h*r) x) → T (u:H) = 0)
    (hl : 1 ≤ l) (hl' : l ≤ A^2) {u : UnitTorusDomain}
    (hu : Screen.Supported u (testing (l*r) x))
    (hv : ‖(u:H)‖ ≤ 2*C*Real.exp (-(δ*(l-1)))) :
    ShellBill ht x r κ (ShellPrice δ L C*ShellGain δ h)
      (2*leak ⌊A⌋₊*ShellPrice δ L C) (T (u:H)) := by
  have hL := (norm_nonneg _).trans hp.bound
  have he : 0 ≤ leak ⌊A⌋₊ := by unfold leak; positivity
  rcases le_or_gt h l with hh|hh
  · have hb := hp.preimage _ hl hl' _ hu
    have hc : ShellBill ht x r κ (Real.exp (17*κ*l)*(L*‖(u:H)‖))
        (2*leak ⌊A⌋₊*L*‖(u:H)‖) (T (u:H)) := tight_shell hb hl hr hr' hk
    refine hc.enlarge (shell_price hl hk hk' hC hL hv hh) ?_
    have h₀ : L*‖(u:H)‖ ≤ ShellPrice δ L C := by
      have ha := shell_price hl hk hk' hC hL hv (show 0 ≤ l by linarith only [hl])
      simpa only [ShellGain,mul_zero,neg_zero,Real.exp_zero,mul_one] using
        (le_mul_of_one_le_left (show 0 ≤ L*‖(u:H)‖ by positivity)
          (Real.one_le_exp_iff.mpr (show 0 ≤ 17*κ*l by have := zero_le_one.trans hl; positivity))).trans ha
    rw [mul_assoc (2*leak _)]
    exact mul_le_mul_of_nonneg_left h₀ (by positivity)
  have hq : Screen.Supported u (testing (h*r) x) := by
    filter_upwards [hu] with y hy
    intro hy'
    exact hy (fun hd => hy' ((show dist y x ≤ l*r from hd).trans
      (mul_le_mul_of_nonneg_right hh.le hr.le)))
  rw [hz (lt_of_le_of_lt (zero_le_one.trans hl) hh) u hq]
  exact ShellBill.zero _ _ _ _ (by unfold ShellPrice ShellGain; positivity)
    (by unfold ShellPrice; positivity)

#print axioms PatchLeg.step
end Gauge.Board
end Critical.Shield.Method.Vary