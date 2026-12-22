import PaperAlignment.EarlierShell

/-! Compact approximants, including the gain for a difference of two columns. -/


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


variable {C δ γ η : ℝ}

def CompactInput (g : H) (x : UnitTorus) (r C δ : ℝ) :=
  ‖g‖ ≤ C ∧ ∀ l : ℝ, 0 ≤ l → ∃ v : UnitTorusDomain,
    Screen.Supported v (testing (l*r) x) ∧ ‖g-(v:H)‖ ≤ C*Real.exp (-(δ*l))

private theorem diff_inside {u v : UnitTorusDomain} (hu : Screen.Supported u (testing R x))
    (hv : Screen.Supported v (testing r x)) (h : r ≤ R) :
    Screen.Supported (u-v) (testing R x) := by
  unfold Screen.Supported
  rw [Submodule.coe_sub]
  filter_upwards [hu,hv,Lp.coeFn_sub (u:H) (v:H)] with y hy hz he
  intro hi
  rw [he,Pi.sub_apply,hy hi,hz (fun hh => hi ((show dist y x ≤ r from hh).trans h)),sub_zero]

theorem CompactInput.steps (hf : CompactInput f x r C δ) (hr : 0 < r) (hd : 0 ≤ δ) :
    ∃ u : ℕ → UnitTorusDomain, u 0 = 0 ∧
      (∀ l, ‖f-(u l:H)‖ ≤ C*Real.exp (-(δ*l))) ∧
      (∀ l, Screen.Supported (u (l+1)-u l) (testing (((l:ℝ)+1)*r) x) ∧
        ‖((u (l+1)-u l:UnitTorusDomain):H)‖ ≤ 2*C*Real.exp (-(δ*l))) := by
  have hc := (norm_nonneg _).trans hf.1
  have h (l : ℕ) : ∃ v : UnitTorusDomain, (l = 0 → v = 0) ∧
      Screen.Supported v (testing ((l:ℝ)*r) x) ∧ ‖f-(v:H)‖ ≤ C*Real.exp (-(δ*l)) := by
    by_cases hz : l = 0
    · subst l
      refine ⟨0,fun _ => rfl,?_,by simpa using hf.1⟩
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with y hy
      exact fun _ => hy
    obtain ⟨v,hv⟩ := hf.2 l (Nat.cast_nonneg _)
    exact ⟨v,fun hh => (hz hh).elim,hv⟩
  choose u hu hv he using h
  refine ⟨u,hu _ rfl,he,?_⟩
  intro l
  have h₀ := hv (l+1)
  have h₁ := he (l+1)
  rw [Nat.cast_succ] at h₀ h₁
  refine ⟨diff_inside h₀ (hv l) (mul_le_mul_of_nonneg_right (by linarith) hr.le),?_⟩
  have h₂ : ‖f-(u (l+1):H)‖ ≤ C*Real.exp (-(δ*l)) :=
    h₁.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc)
  rw [Submodule.coe_sub,show (u (l+1):H)-(u l:H) = (f-(u l:H)) - (f-(u (l+1):H)) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add (he l) h₂).trans_eq (by ring))

theorem CompactInput.twin (hf : CompactInput f x r C δ) (hg : CompactInput g x r C δ)
    (hD : 0 ≤ D) (h : ‖f-g‖ ≤ D*Real.exp (-(γ*R))) :
    CompactInput (f-g) x r ((2*C+D)*Real.exp (-(γ/2*R))) (δ/2) := by
  have hc := (norm_nonneg _).trans hf.1
  have hm (l : ℝ) (hl : 0 ≤ l) : ∃ v : UnitTorusDomain, Screen.Supported v (testing (l*r) x) ∧
      ‖f-g-(v:H)‖ ≤ (2*C+D)*Real.exp (-(γ/2*R))*Real.exp (-(δ/2*l)) := by
    rw [mul_assoc,←Real.exp_add]
    rcases le_total (δ*l) (γ*R) with hx|hx
    · refine ⟨0,?_,?_⟩
      · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with y hy
        exact fun _ => hy
      rw [Submodule.coe_zero,sub_zero]
      exact h.trans (mul_le_mul (by linarith only [hc]) (Real.exp_le_exp.mpr (by linarith only [hx]))
        (Real.exp_pos _).le (by positivity))
    obtain ⟨u,hu,hu'⟩ := hf.2 l hl
    obtain ⟨v,hv,hv'⟩ := hg.2 l hl
    refine ⟨u-v,diff_inside hu hv le_rfl,?_⟩
    rw [Submodule.coe_sub,sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ((add_le_add hu' hv').trans ?_)
    rw [←add_mul]
    exact mul_le_mul (by linarith only [hD]) (Real.exp_le_exp.mpr (by linarith only [hx]))
      (Real.exp_pos _).le (by positivity)
  refine ⟨?_,hm⟩
  rcases le_total 0 (γ*R) with hγ|hγ
  · exact h.trans (mul_le_mul (by linarith only [hc]) (Real.exp_le_exp.mpr (by linarith only [hγ]))
      (Real.exp_pos _).le (by positivity))
  exact (norm_sub_le _ _).trans ((add_le_add hf.1 hg.1).trans
    ((show C+C ≤ 2*C+D by linarith only [hD]).trans (le_mul_of_one_le_right
      (by positivity) (Real.one_le_exp_iff.mpr (by linarith only [hγ])))))

#print axioms CompactInput.steps
#print axioms CompactInput.twin
end Gauge.Board
end Critical.Shield.Method.Vary