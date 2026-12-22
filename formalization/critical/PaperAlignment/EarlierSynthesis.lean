import PaperAlignment.EarlierChargeStep

/-! Recover the preimage at the true radius with an exponentially small residual. -/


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
variable {A L C δ h γ : ℝ} {T : Op}

theorem PatchLeg.total (hp : PatchLeg ht x r A L T) (hr : 0 < r) (hr' : r ≤ 1)
    (hk : 0 ≤ κ) (hk' : 34*κ ≤ δ)
    (hf : CompactInput f x r C δ) (hA : 2 ≤ A)
    (hγ : γ ≤ δ/2) (hγ' : γ ≤ 1/12800)
    (hz : 0 < h → ∀ u : UnitTorusDomain, Screen.Supported u (testing (h*r) x) → T (u:H) = 0) :
    ShellBill ht x r κ (A^2*ShellPrice δ L C*ShellGain δ h)
      (9*A^2*ShellPrice δ L C*Real.exp (-(γ*A^2))) (T f) := by
  let p := ⌊A^2⌋₊
  let a := Real.exp (-(γ*A^2))
  let D := ShellPrice δ L C
  have ha : 1 ≤ A^2 := one_le_pow₀ (by linarith)
  have hc := (norm_nonneg _).trans hf.1
  have hd : 0 ≤ δ := by linarith only [hk,hk']
  have hl := (norm_nonneg _).trans hp.bound
  have hD : 0 ≤ D := by unfold D ShellPrice; positivity
  have hu : (p:ℝ) ≤ A^2 := Nat.floor_le (sq_nonneg _)
  have h₀ : A^2/2 ≤ (p:ℝ) := by
    have hh : A^2/2 ≥ 1 := by nlinarith only [hA]
    unfold p
    linarith only [Nat.lt_floor_add_one (A^2),hh]
  obtain ⟨u,hz',hf',hs⟩ := hf.steps hr hd
  have hb : ShellBill ht x r κ ((p:ℝ)*(D*ShellGain δ h))
      ((p:ℝ)*(2*leak ⌊A⌋₊*D)) (T (u p:H)) := by
    apply ShellBill.iterate (u:=fun l => T (u l:H)) (by simp [hz'])
    intro l hl'
    have h₁ : (l:ℝ)+1 ≤ A^2 := by
      rw [←Nat.cast_succ]
      exact (Nat.cast_le.mpr hl').trans hu
    have h₂ := hs l
    have h₃ := hp.step hr hr' hk hk' hc hz (by linarith only [Nat.cast_nonneg (α:=ℝ) l] : 1 ≤ (l:ℝ)+1) h₁
      h₂.1 (by rw [add_sub_cancel_right]; exact h₂.2)
    rwa [Submodule.coe_sub,map_sub] at h₃
  have h₁ : ‖T f - T (u p:H)‖ ≤ L*(C*a) := by
    rw [←map_sub]
    have he : Real.exp (-(δ*(p:ℝ))) ≤ a :=
      Real.exp_le_exp.mpr (neg_le_neg (by
        linarith only [mul_le_mul_of_nonneg_right hγ (sq_nonneg A),mul_le_mul_of_nonneg_left h₀ hd]))
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hp.bound ((hf' _).trans (mul_le_mul_of_nonneg_left he hc)) (norm_nonneg _) hl)
  refine (hb.perturb h₁).enlarge ?_ ?_
  · rw [mul_assoc (A^2)]
    exact mul_le_mul_of_nonneg_right hu (by unfold ShellGain; positivity)
  have he : 0 ≤ a := (Real.exp_pos _).le
  have hh : L*C ≤ D := by
    unfold D ShellPrice
    exact (show L*C ≤ 2*L*C by nlinarith only [mul_nonneg hl hc]).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr hd))
  have hk₀ := mul_le_mul_of_nonneg_left (Room.patch_leak hA hγ') (by norm_num : (0:ℝ) ≤ 2)
  have hc₀ : 0 ≤ leak ⌊A⌋₊ := by unfold leak; positivity
  have ha' := mul_le_mul hu (mul_le_mul_of_nonneg_right hk₀ hD) (by positivity) (sq_nonneg _)
  have ha'' := mul_le_mul_of_nonneg_right
    (hh.trans (le_mul_of_one_le_left hD ha)) he
  change _ ≤ 9*A^2*D*a
  change (p:ℝ)*(2*leak ⌊A⌋₊*D) ≤ A^2*(2*(4*a)*D) at ha'
  linarith only [ha',ha'']

#print axioms PatchLeg.total
end Gauge.Board
end Critical.Shield.Method.Vary