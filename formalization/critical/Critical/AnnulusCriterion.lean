import Critical.AnnulusTransport

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCriterionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem potential_strong : StronglyMeasurable (c₀).b.V := by
  have hh := g.potential_meas (g.grid.firstFace y) w
  rw [funext (h.potential (g.grid.firstFace y))] at hh
  exact hh

theorem inverse_strong {V R : (ℕ → Ω) → Operator} (c : Elliptic V R K)
    (hv : StronglyMeasurable V) : StronglyMeasurable R := by
  have hf : Continuous (fun x : Set.range V => green c.a c.L x.val) := by
    refine (continuousOn_iff_continuous_restrict (f:=green c.a c.L) (s:=Set.range V)).mp ?_
    rintro _ ⟨z,rfl⟩
    exact (smooth (c.unit z)).continuousAt.continuousWithinAt
  have hh : StronglyMeasurable (rangeFactorization V) :=
    (Embedding.comp_stronglyMeasurable_iff Topology.IsEmbedding.subtypeVal).mp hv
  have he : (fun x : Set.range V => green c.a c.L x.val) ∘ rangeFactorization V = R :=
    funext c.val
  rw [← he]
  exact hf.comp_stronglyMeasurable hh

namespace MotionData
variable (d : MotionData g U) (R : (ℕ → Ω) → Operator)

def affordable : Prop :=
  d.ρ.real univ * (∫ x, ‖d.b.raw x.2 x.1‖^2 ∂(ν₀).prod d.ρ) ≤ Real.exp (52*A)

theorem priced (hc : d.affordable) :
    (Real.exp (12*A)*speed m A)^2 * d.ρ.real univ *
      (∫ x, ‖d.b.raw x.2 x.1‖^2 ∂(ν₀).prod d.ρ) ≤ Real.exp (crudePrice m*A) := by
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans ?_
  rw [speed,← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  have hu : 108+2*historyExponent m ≤ crudePrice m := le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_right hu g.pos.le]

def trajectories (c : d.b.Charts ν₀ d.ρ) : Prop :=
  ∀ᵐ t ∂d.ρ, ∀ b, ∀ hb : b ∈ d.b.active t,
    Nonempty ((c.cell t b hb).Moves R (d.inverse R).L (d.b.h t b.2)) ∧
      ∀ᵐ x ∂gaussianReal 0 1, Nonempty ((c.cell t b hb).Flow R (d.inverse R).L x)

theorem transports (c : d.b.Charts ν₀ d.ρ) (hc : d.affordable) (hR : StronglyMeasurable R)
    (hm : AEStronglyMeasurable (d.inverse R).L ν₀)
    (hk : ∀ᵐ z ∂ν₀, ‖(d.inverse R).L z‖ ≤ speed m A)
    (ht : d.trajectories R c) : d.Transports R :=
  ⟨⟨c,_,d.priced hc⟩,le_rfl,⟨hR,hm,hk,ht⟩⟩

end MotionData

theorem transport (d : MotionData g U) (c : d.b.Charts ν₀ d.ρ) (hc : d.affordable)
    (hm : AEStronglyMeasurable (d.inverse (c₀).G).L ν₀)
    (hk : ∀ᵐ z ∂ν₀, ‖(d.inverse (c₀).G).L z‖ ≤ speed m A)
    (ht : d.trajectories (c₀).G c) : p.Transport h U :=
  ⟨d,d.transports _ c hc (inverse_strong (model (c₀)) (p.potential_strong h)) hm hk ht⟩

theorem fixed_transport (d : MotionData g U) (c : d.b.Charts ν₀ d.ρ) (hc : d.affordable)
    (hm : AEStronglyMeasurable (d.inverse (c₀).fixedG).L ν₀)
    (hk : ∀ᵐ z ∂ν₀, ‖(d.inverse (c₀).fixedG).L z‖ ≤ speed m A)
    (ht : d.trajectories (c₀).fixedG c) : p.FixedTransport h U :=
  ⟨d,d.transports _ c hc (inverse_strong (Lens.Annular.reference (c₀) h.near q.short)
    (p.potential_strong h)) hm hk ht⟩

end Shot
end Gauge
end Critical.Shield.Method.Vary
