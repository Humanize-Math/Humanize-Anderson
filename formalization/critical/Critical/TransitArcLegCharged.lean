import Critical.TransitArcLegCompact
import Critical.AnnulusAverage

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLegChargedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)


open Lens.Annular LinearFlow.Meter Shield.Alarm.OffBall


namespace Shot.Source
variable {V R : (ℕ → Ω) → Operator} (c : Shot.Source s V)

structure Readouts (c : Shot.Source s V) where
  tape : localNoise univ → c.E
  measured : Measurable tape
  tape_eq : ∀ᵐ z ∂ν₀, tape (rawRead W univ z) = c.X z
  mean : localNoise univ → c.H
  strong : StronglyMeasurable mean
  mean_eq : ∀ᵐ z ∂ν₀, mean (rawRead W univ z) = c.b.average c.ρ z

namespace Readouts

variable {c} (e : Readouts c)

def velocity (z : ℕ → Ω) :=
  c.input.rate z (e.mean (rawRead W univ z))

theorem velocity_eq : ∀ᵐ z ∂ν₀, e.velocity z = c.response z := by
  filter_upwards [e.mean_eq] with z hz
  rw [velocity,hz,response]

def correction (R : (ℕ → Ω) → Operator) := MotionData.charge (U:=e.velocity) R

theorem correction_eq (R : (ℕ → Ω) → Operator) :
    e.correction R =ᵐ[ν₀] MotionData.charge (U:=c.response) R :=
  e.velocity_eq.mono fun z hz => congrArg (MotionData.sandwich (R z)) hz

theorem correction_strong (hr : StronglyMeasurable R) (hc : ∀ z, IsCompactOperator (R z)) :
    StronglyMeasurable (e.correction R) := by
  have hh := noise_measured (L:=c.input.rate) c.input.measured_rate hr hc
  exact (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
    (hh.prodMk (e.strong.comp_measurable (rawRead_measurable W univ)))

theorem correction_integrable (hr : StronglyMeasurable R) (hc : ∀ z, IsCompactOperator (R z))
    (hk : ∀ z, ‖R z‖ ≤ K) :
    Integrable (e.correction R) ν₀ := by
  have hi : Integrable (c.b.average c.ρ) ν₀ :=
    (c.charts.aggregate.integrable (by norm_num)).integral_prod_left
  refine (hi.norm.const_mul (K^2*(c.C * ‖c.inject‖))).mono'
    (e.correction_strong hr hc).aestronglyMeasurable ?_
  filter_upwards [e.correction_eq R] with z hz
  rw [hz,MotionData.charge,response,mul_assoc]
  refine ((MotionData.sandwich _).le_opNorm _).trans (mul_le_mul
    ((MotionData.sandwich_bound _).trans (pow_le_pow_left₀ (norm_nonneg _) (hk z) 2))
    ?_ (norm_nonneg _) (sq_nonneg _))
  exact ((c.input.rate z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (c.input.rate_bound z) (norm_nonneg _))

theorem correction_reader (r : KernelReader W R) (hc : ∀ z, IsCompactOperator (R z))
    (hk : ∀ z, ‖R z‖ ≤ K) :
    Nonempty (KernelReader W (e.correction R)) := by
  obtain ⟨T,ht,h₁,h₂⟩ := compact_reader r hc
  let L (u : localNoise univ) := (c.input.grad.D (e.tape u)).comp c.inject
  have hl : ∀ u x, StronglyMeasurable (fun v => L v u x) :=
    fun u x => (c.input.grad.measured (c.inject u) x).comp_measurable e.measured
  let F (u) := MotionData.sandwich (T u) (L u (e.mean u))
  have hf : StronglyMeasurable F :=
    (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
      ((noise_measured (L:=L) hl ht h₁).prodMk e.strong)
  refine ⟨⟨F,hf,?_,e.correction_strong r.strong hc,e.correction_integrable r.strong hc hk⟩⟩
  filter_upwards [e.tape_eq,h₂] with z hz hs
  simp only [F,L,hs,hz]
  rfl

end Readouts
end Shot.Source
end Gauge
end Critical.Shield.Method.Vary
