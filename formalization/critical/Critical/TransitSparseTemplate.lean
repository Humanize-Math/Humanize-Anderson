import Critical.TransitSparseMoment64
import Critical.JointOffTriple

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseTemplateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Sparse
open Tangent.Even Spatial OffBall.Source
open scoped ENNReal
local notation "μ" => (volume : Measure UnitTorus)

def CanPay (β c M : ℝ) :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (S : Set Ω)
    {E : Set Ω}, MeasurableSet E → (P : Measure Ω).real E ≤ Real.exp (-8*M) →
    ∀ {w : ℝ}, 0 < w → ∀ b : UnitTorus, ∃ p : Pulse P S 32 (allowance β M),
      ∀ z x u, OffBall.Source.edge c w b x * pulseBill β M E z = (w^4/2)*p.κ x*p.X (z,x) u

theorem canPay {c : ℝ} (hb : 0 < β) (hc : 0 < c) : ∀ᶠ M : ℝ in atTop, CanPay β c M := by
  obtain ⟨C,hC,hc'⟩ := edges hc
  filter_upwards [bill_payment hb hC] with M hm Ω _ P S E hE he w hw b
  let k := fun x => OffBall.Source.edge c w b x / ((C+1)*w^4)
  have hc : Continuous (OffBall.Source.edge c w b) := by unfold OffBall.Source.edge; fun_prop
  have hk : Continuous k := hc.div_const _
  have ht : (∫ x, k x ∂μ) ≤ 1 := by
    unfold k
    rw [integral_div,div_le_iff₀ (by positivity),one_mul]
    exact (hc' hw b).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (by positivity))
  let v := fun z => 2*(C+1)*pulseBill β M E z
  have hf : Measurable v := measurable_const.mul (pulseBill_measurable _ _ hE)
  have hv : Bound ((P : Measure Ω).restrict S) 64 v (allowance β M) :=
    (hm hE he).mono_measure Measure.restrict_le_self
  let p : Pulse P S 32 (allowance β M) :=
    { pos := hv.pos
      order := by decide
      κ := k
      kernel := hk.measurable
      finite := hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      nonneg := fun _ => div_nonneg (Real.exp_pos _).le (by positivity)
      mass := ht
      X := fun y _ => v y.1
      joint := hf.comp (measurable_fst.comp measurable_fst)
      sign := fun _ _ _ => mul_nonneg (by positivity) (pulseBill_nn _ _ _ _)
      bounded := fun z => ⟨v z,fun _ _ => le_rfl⟩
      moment := fun _ _ => hv.upper }
  refine ⟨p,?_⟩
  intro z x u
  change _ = w^4/2 * (OffBall.Source.edge c w b x / ((C+1)*w^4)) * (2*(C+1)*pulseBill β M E z)
  field_simp
  ring

end Sparse

end Gauge.Shot
end Critical.Shield.Method.Vary
