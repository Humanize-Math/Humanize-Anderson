import Critical.TransitHeatRareJet
import Critical.TransitPointCrude

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatRareEndInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


variable {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] {U : (ℕ → Ω) → UnitTorusOperator}

private theorem rare_second (hA : 0 ≤ A) (hm : μ.real univ ≤ Real.exp (-scatterPrice m*A))
    (hi : Integrable (fun z => ‖U z‖^2) μ)
    (hi' : Integrable (fun z => ‖U z‖^4) μ)
    (hu : (∫ z, ‖U z‖^4 ∂μ) ≤ Real.exp (2*crudePrice m*A)) :
    Cost μ (fun z => ‖U z‖^2) (Real.exp (-100*A)) := by
  let d := Real.exp (-(200+2*crudePrice m)*A)
  have hd : 0 < d := Real.exp_pos _
  have hh (z) : 2*‖U z‖^2 ≤ d*‖U z‖^4 + d⁻¹ := by
    apply le_of_mul_le_mul_left _ hd
    rw [mul_add,mul_inv_cancel₀ hd.ne']
    nlinarith only [sq_nonneg (d*‖U z‖^2-1)]
  have he := integral_mono (hi.const_mul 2) ((hi'.const_mul d).add (integrable_const d⁻¹)) hh
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_add (hi'.const_mul d) (integrable_const d⁻¹),
    integral_const_mul,integral_const,smul_eq_mul] at he
  have ha : d*Real.exp (2*crudePrice m*A) = Real.exp (-100*A)^2 := by
    unfold d
    rw [← Real.exp_add,← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hb : Real.exp (-scatterPrice m*A)*d⁻¹ ≤ Real.exp (-100*A)^2 := by
    unfold d scatterPrice
    rw [← Real.exp_neg,← Real.exp_add,← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith only [mul_nonneg (historyExponent_nonneg m) hA,
      mul_le_mul_of_nonneg_right (le_abs_self (crudePrice m)) hA,
      mul_nonneg (abs_nonneg (crudePrice m)) hA,hA]
  exact ⟨hi,by linarith only [he,(mul_le_mul_of_nonneg_left hu hd.le).trans_eq ha,
    (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ d⁻¹)).trans hb]⟩

theorem terminal_rare {X : ℝ} {v : Input} (ha : s.Account X) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hy : -A/100 ≤ y) (hb : y ≤ 0) (hv : ‖v‖ ≤ Real.exp (8*A)) (hF : RareFields W φ X)
    (hμ : μ ≤ ν₀) (hm : μ.real univ ≤ Real.exp (-scatterPrice m*A))
    (hU : AEStronglyMeasurable U ν)
    (hi : Integrable (fun z => ‖U z‖^2) ν₀) (hi' : Integrable (fun z => ‖U z‖^4) ν₀)
    (hu : (∫ z, ‖U z‖^4 ∂ν₀) ≤ Real.exp (2*crudePrice m*A)) :
    Cost (μ.restrict (h.safe j₀)) (fun z => ‖p.terminal h v (p.shiftedJet h v U) z‖^2)
      (Real.exp (-70*A)) := by
  have h₁ := jet_rare h ha hw p.bound hv hF hμ hm
  have h₂ := (rare_second s.pos.le hm (hi.mono_measure hμ) (hi'.mono_measure hμ)
    ((integral_mono_measure hμ (.of_forall fun _ => by positivity) hi').trans hu)).restrict
      (ξ := μ.restrict (h.safe j₀)) (fun _ => sq_nonneg _) Measure.restrict_le_self
  have h₃ : Cost μ (fun _ => 1) (Real.exp (-100*A)) := by
    refine ⟨integrable_const _,?_⟩
    rw [integral_const,smul_eq_mul,mul_one,← Real.exp_nat_mul]
    refine hm.trans (Real.exp_le_exp.mpr ?_)
    push_cast
    linarith only [mul_le_mul_of_nonneg_right (scatterPrice_large m) s.pos.le,s.pos]
  have hi₀ := (p.terminal_meas h hw v hU).mono_measure (Measure.restrict_mono le_rfl hμ)
  have hx := ha.pos
  refine (Cost.crude_aux hi₀ h₁ h₂ (h₃.restrict (fun _ => zero_le_one)
    Measure.restrict_le_self) (fun z => p.raw_bound h ha hy hb hv z _ _)).increase
      (by positivity) ?_
  have h₄ : 3 ≤ X := by linarith only [ha.large]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₄
    (by positivity : 0 ≤ X^14)) (Real.exp_pos _).le).trans_eq ?_
  rw [ha.ambient,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
  push_cast
  ring_nf


end Gauge.Shot
end Critical.Shield.Method.Vary
