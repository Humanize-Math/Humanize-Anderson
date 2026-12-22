import Critical.AnnulusMeasured

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem arc_measured {V R : (ℕ → Ω) → Operator}
    (c : Elliptic V R K) (hr : StronglyMeasurable R)
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Y N' : (ℕ → Ω) → ℝ} {D : (ℕ → Ω) → H} {T : (ℕ → Ω) → H →L[ℝ] Operator}
    {a : Tangent.Region ν₀ Y N' D} {t : ℝ} (l : a.Arc V T t)
    (h : ∀ x, StronglyMeasurable (fun z => l.ξ z x)) :
    StronglyMeasurable (l.charge R) := by
  let f (z : a.α × a.X) := a.sample (z.1,t)
  have hf : Measurable f := a.law.measurable.comp (measurable_fst.prodMk measurable_const)
  exact sandwich_strong (T:=l.ξ) (R:=R ∘ f) h (hr.comp_measurable hf) (fun z => c.compact _)

namespace MotionData
variable {d : MotionData g U} {V R : (ℕ → Ω) → Operator}

/-- Both screening conventions use the same charged potential, on the
same charts. Only actions on fixed vectors enter its regularity tests. -/
structure Potential (d : MotionData g U) (V : (ℕ → Ω) → Operator) where
  separable : TopologicalSpace.SeparableSpace d.H
  dual : SecondCountableTopology (d.H →L[ℝ] ℝ)
  charts : d.b.Charts ν₀ d.ρ
  budget : d.affordable
  measured : ∀ u x, StronglyMeasurable (fun z => d.L z u x)
  bounded : ∀ᵐ z ∂ν₀, ‖d.L z‖ ≤ (β/2)^2 * speed m A
  laws : ∀ᵐ t ∂d.ρ, ∀ b, ∀ hb : b ∈ d.b.active t,
    Nonempty ((charts.cell t b hb).Line V d.L (d.b.h t b.2)) ∧
      ∀ᵐ x ∂gaussianReal 0 1, ∃ l : (charts.cell t b hb).Arc V d.L x,
        ∀ e, StronglyMeasurable (fun z => l.ξ z e)

theorem Potential.charge (e : d.Potential V) (c : Elliptic V R K)
    (hk : 0 ≤ K) (hu : K*(β/2) ≤ 1) (hv : StronglyMeasurable V) : d.Transports R := by
  letI := e.separable
  letI := e.dual
  have hr := inverse_strong c hv
  refine d.transports R e.charts e.budget hr
    (noise_measured (L:=d.L) e.measured hr c.compact).aestronglyMeasurable ?_ ?_
  · filter_upwards [d.charge_bound R c.upper e.bounded] with z hz
    refine hz.trans ?_
    rw [← mul_assoc,← mul_pow]
    have hi : (K*(β/2))^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (mul_nonneg hk (half_pos q.beta).le) hu 2
    exact mul_le_of_le_one_left (Real.exp_pos _).le hi
  · filter_upwards [e.laws] with t ht
    intro b hb
    obtain ⟨⟨l⟩,hl⟩ := ht b hb
    refine ⟨⟨l.moves c⟩,?_⟩
    filter_upwards [hl] with u hu
    obtain ⟨r,hm⟩ := hu
    exact ⟨r.flow c (arc_measured c hr r hm)⟩

end MotionData

theorem transport_both {d : MotionData g U} (e : d.Potential (g.potentialAt (g.grid.firstFace y) w)) :
    p.Transport h U ∧ p.FixedTransport h U := by
  rw [funext (h.potential (g.grid.firstFace y))] at e
  have hs : (c₀).S ≤ 1 := (p.scan_time h).le.trans p.shot_unit
  have hb := q.beta
  constructor
  · refine ⟨d,e.charge (model (c₀)) (div_nonneg (c₀).positive.le hb.le) ?_
      (p.potential_strong h)⟩
    rw [div_mul_eq_mul_div,div_le_iff₀ hb,one_mul]
    exact (mul_le_of_le_one_left (half_pos hb).le hs).trans (half_le_self hb.le)
  · refine ⟨d,e.charge (Lens.Annular.reference (c₀) h.near q.short)
      (div_nonneg (c₀).positive.le (half_pos hb).le) ?_ (p.potential_strong h)⟩
    rw [div_mul_cancel₀ _ (half_pos hb).ne']
    exact hs

end Shot
end Gauge
end Critical.Shield.Method.Vary
