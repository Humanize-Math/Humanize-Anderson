import Critical.TangentSlotPulseLegs
import Critical.TangentSlotPulseLens

/-! Weighted estimates for a shell at its true observation scale, followed by summation. -/

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance trueShellInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem LocalLeg.join (hf : LocalLeg ht f x r κ D) (hg : LocalLeg ht g x r κ M) :
    LocalLeg ht (f+g) x r κ (D+M) := by
  obtain ⟨u,hu,hu'⟩ := hf
  obtain ⟨v,hv,hv'⟩ := hg
  exact ⟨u+v,by rw [map_add]; exact (norm_add_le _ _).trans (add_le_add hu hv),
    by rw [map_add,hu',hv']⟩

theorem tight_shell {l : ℝ} (hf : Tight ht x (2*(l*r)) M E f) (hl : 1 ≤ l)
    (hr : 0 < r) (hu : r ≤ 1) (hk : 0 ≤ κ) :
    ∃ g, LocalLeg ht g x r κ (Real.exp (17*κ*l)*M) ∧ ‖f-g‖ ≤ E := by
  obtain ⟨u,hu',h₀,h₁⟩ := hf
  refine ⟨_,⟨u,?_,rfl⟩,h₁⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₀ (Real.exp_pos _).le)
  refine norm_exponentialWeight_source_le _ (E:=testing (2*(l*r)) x) ?_ u ?_
  · intro y hy
    have hh : dist y x ≤ 2*(l*r) := hy
    refine (screeningDistanceWeight_bounds x y hr hu hk).2.trans ?_
    have he : 2*Real.pi*dist y x ≤ 2*4*(2*(l*r)) := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left Real.pi_le_four (by norm_num : (0:ℝ) ≤ 2)) dist_nonneg).trans
      (mul_le_mul_of_nonneg_left hh (by norm_num))
    exact (mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left hr.le hl) he)
      (div_nonneg hk hr.le)).trans_eq (by field_simp; ring)
  · filter_upwards [hu'] with y hy
    exact fun hh => hy (not_le.mp hh)

def ShellBill (ht : 0 < t) (x : UnitTorus) (r κ D E : ℝ) (f : H) :=
  ∃ g, LocalLeg ht g x r κ D ∧ ‖f-g‖ ≤ E

variable {F G : ℝ}
theorem ShellBill.add (hf : ShellBill ht x r κ D E f) (hg : ShellBill ht x r κ M F g) :
    ShellBill ht x r κ (D+M) (E+F) (f+g) := by
  obtain ⟨u,hu,hu'⟩ := hf
  obtain ⟨v,hv,hv'⟩ := hg
  refine ⟨_,hu.join hv,?_⟩
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add hu' hv')

theorem ShellBill.sub (hf : ShellBill ht x r κ D E f) (hg : ShellBill ht x r κ M F g) :
    ShellBill ht x r κ (D+M) (E+F) (f-g) := by
  obtain ⟨u,hu,hu'⟩ := hf
  obtain ⟨v,hv,hv'⟩ := hg
  refine ⟨_,hu.sub hv,?_⟩
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (add_le_add hu' hv')

theorem ShellBill.enlarge (hf : ShellBill ht x r κ D E f) (hD : D ≤ M) (hE : E ≤ F) :
    ShellBill ht x r κ M F f := by
  obtain ⟨u,hu,hu'⟩ := hf
  exact ⟨u,hu.increase hD,hu'.trans hE⟩

theorem ShellBill.perturb (hf : ShellBill ht x r κ D E f) (hg : ‖g-f‖ ≤ F) :
    ShellBill ht x r κ D (E+F) g := by
  obtain ⟨u,hu,hu'⟩ := hf
  refine ⟨u,hu,?_⟩
  rw [←sub_add_sub_cancel g f u,add_comm E]
  exact (norm_add_le _ _).trans (add_le_add hg hu')

theorem ShellBill.zero (ht : 0 < t) (x : UnitTorus) (r κ : ℝ)
    (hd : 0 ≤ D) (he : 0 ≤ E) : ShellBill ht x r κ D E 0 := by
  exact ⟨0,⟨0,by simpa only [map_zero,norm_zero] using hd,by rw [map_zero]⟩,
    by simpa only [sub_zero,norm_zero] using he⟩

theorem ShellBill.iterate {p : ℕ} {u : ℕ → H} (h₀ : u 0 = 0)
    (hstep : ∀ l < p, ShellBill ht x r κ D E (u (l+1)-u l)) :
    ShellBill ht x r κ ((p:ℝ)*D) ((p:ℝ)*E) (u p) := by
  induction p with
  | zero =>
    rw [h₀,Nat.cast_zero,zero_mul,zero_mul]
    exact .zero _ _ _ _ le_rfl le_rfl
  | succ p ih =>
    have h := (ih (fun l hl => hstep l (by omega))).add (hstep p (by omega))
    rw [add_sub_cancel] at h
    rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact h

#print axioms tight_shell
#print axioms ShellBill.iterate
end Gauge.Board
end Critical.Shield.Method.Vary