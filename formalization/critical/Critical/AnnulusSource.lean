import Critical.AnnulusCycle

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularSourceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



namespace Shot
variable (p : g.Shot y) (h : g.Room w)
  {v : Input} {U : (ℕ → Ω) → Operator} {D : ℝ}
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y
local notation "E₀" => h.safe (g.grid.firstFace y)

open Tangent


open Lens.Annular
open LinearFlow.Meter

open Tangent.Cylindrical



/-- Source data before differentiating the operator or the shielding.
The affine scalar coordinate and the rotated independent block use the
same smoothing map. -/
structure Source (g : Gauge W φ m B A) (V : (ℕ → Ω) → Operator) where
  E : Type
  [en : NormedAddCommGroup E]
  [es : NormedSpace ℝ E]
  [em : MeasurableSpace E]
  [eb : BorelSpace E]
  [ec : SecondCountableTopology E]
  H : Type
  [hn : NormedAddCommGroup H]
  [hs : NormedSpace ℝ H]
  [hc : CompleteSpace H]
  [separable : TopologicalSpace.SeparableSpace H]
  [dual : SecondCountableTopology (H →L[ℝ] ℝ)]
  Γ : Type
  I : Type
  [meas : MeasurableSpace Γ]
  ρ : Measure Γ
  [finite : IsFiniteMeasure ρ]
  b : Tangent.Motion (ℕ → Ω) Γ I H
  charts : b.Charts ν₀ ρ
  budget : ρ.real univ * (∫ x, ‖b.raw x.2 x.1‖^2 ∂(ν₀).prod ρ) ≤ Real.exp (52*A)
  X : (ℕ → Ω) → E
  field : E → Operator
  inject : H →L[ℝ] E
  measured : Measurable X
  shifts : Rich ((ν₀).map X)
  C : ℝ≥0
  lip : LipschitzWith C field
  value : ∀ᵐ z ∂ν₀, field (X z) = V z
  size : C * ‖inject‖ ≤ (β/2)^2 * speed m A
  rotations : ∀ᵐ t ∂ρ, ∀ i, ∀ hi : i ∈ b.active t,
    Nonempty (Spin (charts.cell t i hi) X inject (b.h t i.2))

namespace Source
attribute [instance] en es em eb ec hn hs hc separable dual meas finite
variable {V R : (ℕ → Ω) → Operator} (s : Source g V)

def input : Inputs ν₀ s.X V s.inject s.field s.C where
  measured := s.measured
  lip := s.lip
  value := s.value
  grad := (s.shifts.variation s.lip).some

def response (z : ℕ → Ω) := s.input.rate z (s.b.average s.ρ z)

def motion : MotionData g s.response where
  H := s.H
  Γ := s.Γ
  I := s.I
  ρ := s.ρ
  b := s.b
  L := s.input.rate
  eq := rfl

theorem charge (hv : StronglyMeasurable V) (c : Elliptic V R K) (hk : 0 ≤ K) (hu : K*(β/2) ≤ 1) :
    s.motion.Transports R := by
  have hr := inverse_strong c hv
  refine s.motion.transports _ s.charts s.budget hr
    (noise_measured (L:=s.input.rate) s.input.measured_rate hr c.compact).aestronglyMeasurable ?_ ?_
  · have hh : ∀ᵐ z ∂ν₀, ‖s.motion.L z‖ ≤ (β/2)^2 * speed m A :=
      .of_forall fun z => (s.input.rate_bound z).trans s.size
    filter_upwards [s.motion.charge_bound R c.upper hh] with z hz
    refine hz.trans ?_
    rw [← mul_assoc,← mul_pow]
    have hi : (K*(β/2))^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (mul_nonneg hk (half_pos q.beta).le) hu 2
    exact mul_le_of_le_one_left (Real.exp_pos _).le hi
  · filter_upwards [s.rotations] with t ht
    intro b hb
    obtain ⟨k⟩ := ht b hb
    exact ⟨⟨k.slide s.input c⟩,k.cycle s.input c hr⟩

end Source

theorem from_source (b : Source g (g.potentialAt (g.grid.firstFace y) w)) :
    p.Transport h b.response ∧ p.FixedTransport h b.response := by
  have hs : (c₀).S ≤ 1 := (p.scan_time h).le.trans p.shot_unit
  have hb := q.beta
  have he : g.potentialAt (g.grid.firstFace y) w = (c₀).b.V :=
    funext (h.potential (g.grid.firstFace y))
  have hv : StronglyMeasurable (g.potentialAt (g.grid.firstFace y) w) := by
    rw [he]; exact p.potential_strong h
  constructor
  · have c : Elliptic (g.potentialAt (g.grid.firstFace y) w) (c₀).G ((c₀).S/β) :=
      he.symm ▸ model (c₀)
    refine ⟨b.motion,b.charge hv c (div_nonneg (c₀).positive.le hb.le) ?_⟩
    rw [div_mul_eq_mul_div,div_le_iff₀ hb,one_mul]
    exact (mul_le_of_le_one_left (half_pos hb).le hs).trans (half_le_self hb.le)
  · have c : Elliptic (g.potentialAt (g.grid.firstFace y) w) (c₀).fixedG ((c₀).S/(β/2)) :=
      he.symm ▸ Lens.Annular.reference (c₀) h.near q.short
    refine ⟨b.motion,b.charge hv c (div_nonneg (c₀).positive.le (half_pos hb).le) ?_⟩
    rw [div_mul_cancel₀ _ (half_pos hb).ne']
    exact hs

end Shot
end Gauge
end Critical.Shield.Method.Vary

