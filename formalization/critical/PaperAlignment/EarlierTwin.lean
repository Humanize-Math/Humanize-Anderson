import PaperAlignment.EarlierSynthesis

/-! Gain at the observation scale for the difference between two returned insertion terms. -/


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
open Shot.Thermal Shot.Backheat



local notation "H" => UnitTorusL2
variable {r R κ D M E t : ℝ} {x : UnitTorus} {ht : 0 < t} {f g : H}


local notation "Op" => UnitTorusOperator
variable {A L C δ h γ η α : ℝ} {S T : Op}

def TwinPrice (δ L C D : ℝ) :=
  ShellPrice (δ/2) L (2*C+D) + ShellPrice δ (2*L) C

theorem PatchLeg.pair (hp : PatchLeg ht x r A L T) (hq : PatchLeg ht x r A L S)
    (hr : 0 < r) (hr' : r ≤ 1) (hk : 0 ≤ κ) (hk' : 34*κ ≤ δ/2)
    (hf : CompactInput f x r C δ) (hg : CompactInput g x r C δ) (hA : 2 ≤ A)
    (hγ : γ ≤ δ/4) (hγ' : γ ≤ 1/12800)
    (hD : 0 ≤ D) (hR : 0 ≤ R) (hη : 0 ≤ η) (hα : α ≤ η/2) (hα' : α ≤ δ/20)
    (hfg : ‖f-g‖ ≤ D*Real.exp (-(η*R)))
    (hz : ∀ u : UnitTorusDomain, Screen.Supported u (testing (R/10*r) x) → T (u:H) = S (u:H)) :
    ShellBill ht x r κ (A^2*TwinPrice δ L C D*Real.exp (-(α*R)))
      (9*A^2*TwinPrice δ L C D*Real.exp (-(γ*A^2))) (T f - S g) := by
  have hd : 0 ≤ δ := by linarith only [hk,hk']
  have hc := (norm_nonneg _).trans hf.1
  have hl := (norm_nonneg _).trans hp.bound
  have h₀ := hp.total hr hr' hk hk' (hf.twin hg hD hfg) hA
    (by linarith only [hγ]) hγ' (h:=0) (fun hh => (lt_irrefl _ hh).elim)
  have h₁ := (hp.sub hq).total hr hr' hk (by linarith only [hd,hk'] : 34*κ ≤ δ) hg hA
    (by linarith only [hγ,hd]) hγ' (h:=R/10)
    (fun _ u hu => by rw [ContinuousLinearMap.sub_apply,hz u hu,sub_self])
  have hj := h₀.add h₁
  rw [map_sub,ContinuousLinearMap.sub_apply,sub_add_sub_cancel] at hj
  let X := ShellPrice (δ/2) L (2*C+D)
  let Y := ShellPrice δ (2*L) C
  have hx : 0 ≤ X := by unfold X ShellPrice; positivity
  have hy : 0 ≤ Y := by unfold Y ShellPrice; positivity
  have he : Real.exp (-(η/2*R)) ≤ Real.exp (-(α*R)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hα hR))
  have he' : ShellGain δ (R/10) ≤ Real.exp (-(α*R)) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hα' hR])
  have het : Real.exp (-(η/2*R)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hrw : ShellPrice (δ/2) L ((2*C+D)*Real.exp (-(η/2*R))) =
      X*Real.exp (-(η/2*R)) := by unfold X ShellPrice; ring
  rw [hrw,show ShellGain (δ/2) 0 = 1 by simp [ShellGain],mul_one] at hj
  refine hj.enlarge ?_ ?_
  · change _ ≤ A^2*(X+Y)*Real.exp (-(α*R))
    rw [←mul_assoc (A^2) X,mul_add (A^2) X Y,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
      (mul_le_mul_of_nonneg_left he' (by unfold ShellPrice; positivity))
  change _ ≤ 9*A^2*(X+Y)*Real.exp (-(γ*A^2))
  rw [mul_add (9*A^2) X Y,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right hx het) (by positivity)) (Real.exp_pos _).le) le_rfl

#print axioms PatchLeg.pair
end Gauge.Board
end Critical.Shield.Method.Vary