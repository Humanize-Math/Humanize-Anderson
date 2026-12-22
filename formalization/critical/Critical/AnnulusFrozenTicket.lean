import Critical.AnnulusFrozenRemainder

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenTicketFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
namespace Room
open Shot Shot.Backheat Tangent Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {i l n f o a b : ℕ} {u σ H η : ℝ} {μ : Measure (ℕ → Ω)}
  {h : s.Room w} {E : Set (ℕ → Ω)} {T : (ℕ → Ω) → Op}
local notation "touching" => fun x => h.frozen_touch l x \ E
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)

variable {c : ℝ} {v : Input} {V : (ℕ → Ω) → ℕ → Op}
local notation "E₀" => Real.exp (c*A)*H

def frozenStamped (h : s.Room w) {i : ℕ} (hi : i < s.grid.k) (l a b : ℕ)
    (u H σ : ℝ) (μ : Measure (ℕ → Ω)) (E : Set (ℕ → Ω))
    (v : Input) (V : (ℕ → Ω) → ℕ → Op) :=
  ∃ T : (ℕ → Ω) → Op, StronglyMeasurable T ∧
    (∀ᵐ z ∂μ, sandwich (h.frozenFace hi) z v.2.1 (V z i) = T z) ∧
    frozenAhead s i l a b u H σ μ E T

def frozenCurrent (h : s.Room w) (l : ℕ) (σ : ℝ)
    (U : (ℕ → Ω) → Op) (V : (ℕ → Ω) → ℕ → Op) (z : ℕ → Ω) (x : UnitTorus) :=
  σ*‖h.frozenVectorRate l z 0 (U z - V z l) x‖

theorem frozen_ticket [IsFiniteMeasure μ]
    (ha : s.Account (Real.exp (2*A))) (hm : ((s.grid.k:ℝ)+1)*2 ≤ Real.exp (2*A))
    (hμ : μ ≤ ν₀) (hs : 0 < σ) (hh : 0 ≤ H) (hv : σ*‖kinetic v.2.1‖ ≤ (E₀))
    (hl : l < s.grid.k) (hi : i < l) (hp : FrozenCoarse (P:=P) i l μ V σ (E₀))
    {U : (ℕ → Ω) → Op} (p : ℕ) (η : ℝ) (he : MeasurableSet E)
    (hd : h.FrozenDiscount l a b u)
    (ht : h.frozenStamped (hi.trans hl) l a b u H σ μ E v V)
    (hu : frozenHistory s l a b u H μ E (h.frozenCurrent l σ U V))
    (hR : t₀ ≤ A^o*s.grid.t (i+1)) :
    ∃ Z : (ℕ → Ω) → ℝ, (∀ᵐ z ∂μ, ∀ r ∈ Finset.Icc i l, ‖V z r‖ ≤ Z z) ∧
      Guard μ (touching)
        (fun z x => A^p*(Real.exp (-η*A)*(σ*‖kinetic v.2.1‖) +
           σ*h.frozenEarly l (hi.trans hl) z x v (V z) η (Z z)) +
           h.frozenCurrent l σ U V z x) (Board.loss o p b A c η H) := by
  obtain ⟨R,Z,hM,hP,hC,hZ⟩ := h.frozen_remainder ha hm hμ hs hh hv hl hi hp η
  obtain ⟨T,hT,hT',ht'⟩ := ht
  have hr : Guard μ (touching) (fun z _ => R z) (Real.exp ((c+25-η)*A)*H) :=
    ⟨fun z _ => R z,hM.comp measurable_fst,fun z _ => hP z,
      fun z => ⟨R z,fun _ => le_rfl⟩,fun _ => hC.mono_measure hμ,
      Eventually.of_forall fun _ _ _ => le_rfl⟩
  have hw := ((frozen_passage hμ hs hh hd hT ht' he hR).add hr).scale (pow_nonneg s.pos.le p)
  obtain ⟨Y,hY,hy,hb,hc,hm'⟩ := hw.add (frozen_history hμ hh hd hu)
  refine ⟨Z,hZ.mono (fun _ hz => hz.1),Y,hY,hy,hb,hc,?_⟩
  filter_upwards [hZ,hm',hT'] with z hz ht he'
  intro x hx
  have hz' := hz.2 x
  rw [he'] at hz'
  exact (add_le_add (mul_le_mul_of_nonneg_left hz' (pow_nonneg s.pos.le p)) le_rfl).trans (ht x hx)

end Room
end Gauge
end Critical.Shield.Method.Vary
