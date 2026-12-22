import Critical.TransitPointRaw

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPointCrudeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


variable {μ ξ : Measure Y} {C L : ℝ}

theorem Cost.restrict {f : Y → ℝ} (h : Cost μ f C) (hf : ∀ z, 0 ≤ f z)
    (ht : ξ ≤ μ) : Cost ξ f C :=
  ⟨h.1.mono_measure ht,(integral_mono_measure ht (.of_forall hf) h.1).trans h.2⟩

theorem Cost.increase {f : Y → ℝ} (h : Cost μ f C) (hc : 0 ≤ C) (hl : C ≤ L) :
    Cost μ f L := ⟨h.1,h.2.trans (pow_le_pow_left₀ hc hl _)⟩

theorem Cost.crude_aux {f g h : Y → UnitTorusOperator}
    (hm : AEStronglyMeasurable h μ)
    (hv : Cost μ (fun z => ‖f z‖^2) C)
    (hu : Cost μ (fun z => ‖g z‖^2) C)
    (hc : Cost μ (fun _ => 1) C)
    (he : ∀ z, ‖h z‖ ≤ L*(1+‖f z‖+‖g z‖)) :
    Cost μ (fun z => ‖h z‖^2) (3*L*C) := by
  let R z := 3*L^2*(1+‖f z‖^2+‖g z‖^2)
  have h₀ : Integrable (fun z => 1+‖f z‖^2) μ := hc.1.add hv.1
  have hi : Integrable R μ := (h₀.add hu.1).const_mul _
  have hb (z) : ‖h z‖^2 ≤ R z := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (he z) 2).trans ?_
    unfold R
    rw [mul_pow,mul_comm (3:ℝ),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith only [sq_nonneg (1-‖f z‖),sq_nonneg (1-‖g z‖),sq_nonneg (‖f z‖-‖g z‖)]
  have ht : Integrable (fun z => ‖h z‖^2) μ :=
    hi.mono' ((continuous_norm.pow 2).comp_aestronglyMeasurable hm)
      (.of_forall fun z => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (hb z))
  refine ⟨ht,(integral_mono ht hi hb).trans ?_⟩
  unfold R
  rw [integral_const_mul,integral_add h₀ hu.1,integral_add hc.1 hv.1]
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hc.2 hv.2) hu.2)
    (by positivity : 0 ≤ 3*L^2)).trans_eq (by ring)

variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


variable {v : Input} {U : (ℕ → Ω) → UnitTorusOperator}

def crude (m : Method q.setup) (H : ℝ) := historyExponent m+52+|H|

theorem earlier_crude {H X : ℝ} (ha : s.Account X) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hx : -A/100 ≤ x) (hb : x ≤ 0) (hi : i₀ ≤ j₀) (hv : ‖v‖ ≤ Real.exp (8*A))
    (hm : AEStronglyMeasurable U ν₀)
    (hu : Cost ν₀ (fun z => ‖U z‖^2) (Real.exp (H*A))) :
    Cost ν (fun z => ‖r.terminal h v (r.shiftedJet h v U) z‖^2) (Real.exp (crude m H*A)) := by
  let R := Real.exp ((historyExponent m+22+|H|)*A)
  have hc : 1 ≤ R := Real.one_le_exp_iff.mpr (mul_nonneg
    (by linarith only [historyExponent_nonneg m,abs_nonneg H]) s.pos.le)
  have hr := zero_lt_one.trans_le hc
  have h₀ : ν ≤ (ν₀).restrict (h.safe i₀) :=
    Measure.restrict_mono (later_safe h hi) le_rfl
  have h₁ : Cost ν (fun z => ‖h.jet v s.surface i₀ z‖^2) R := by
    refine ((jet_crude h ha hw r.bound hv).restrict (fun _ => sq_nonneg _) h₀).increase
      (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) s.pos.le
  have h₂ : Cost ν (fun z => ‖U z‖^2) R := by
    refine (hu.restrict (ξ := ν) (fun _ => sq_nonneg _) Measure.restrict_le_self).increase
      (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right
      (by linarith only [historyExponent_nonneg m,le_abs_self H]) s.pos.le
  have h₃ : Cost ν (fun _ => 1) R := by
    have hh : Cost ν₀ (fun _ => 1) R := ⟨integrable_const _,by simpa using one_le_pow₀ hc (n := 2)⟩
    exact hh.restrict (fun _ => zero_le_one) Measure.restrict_le_self
  have hi' := (r.terminal_meas h hw v (hm.mono_measure Measure.restrict_le_self)).mono_measure h₀
  refine (Cost.crude_aux hi' h₁ h₂ h₃ (fun z => r.raw_bound h ha hx hb hv z _ _)).increase
    (by positivity) ?_
  have h₄ : 3 ≤ X := by linarith only [ha.large]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₄
    (by positivity : 0 ≤ X^14)) hr.le).trans_eq ?_
  unfold R crude
  rw [ha.ambient,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
  push_cast
  ring_nf

end Gauge.Shot
end Critical.Shield.Method.Vary
