import Critical.TransitArcScalarTable
import Critical.TransitArcScalarInvariant
import Critical.TangentFlowSpaceSensor

/-! Cancellation for any polynomial formed from a common Gaussian motion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)


namespace Shot

variable {g : Gauge W φ m B A} {U : (ℕ → Ω) → Operator}


namespace MotionData
variable {d : MotionData g U} {v : (ℕ → Ω) → Operator} {F G : (ℕ → Ω) → ℂ} {D E : (ℕ → Ω) → Operator →L[ℝ] ℂ}

open Cubic
variable {c : ℂ}

variable {ι : Type} [DecidableEq ι] {X Y : ι → Slot (ℕ → Ω)}
open Cubic.Ordered

theorem Compensated.pile_all (hx : ∀ i, Compensated (P:=P) U v c (X i) (Y i))
    (S : Finset ι) (hS : S.Nonempty) :
    Compensated (P:=P) U v c (pile X S) (pile Y S) := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @insert i S hi ih =>
    by_cases hs : S.Nonempty
    · rw [pile_insert X S hi,pile_insert Y S hi]
      exact (hx i).merge (ih hs)
    rw [Finset.not_nonempty_iff_eq_empty.mp hs,Finset.insert_empty,pile_single,pile_single]
    exact hx i

theorem Compensated.linear [Fintype ι] (hx : ∀ i, Compensated (P:=P) U v c (X i) (Y i))
    (ht : d.Transports v) : Cubic.Ordered.linear ν₀ X = Cubic.Ordered.linear ν₀ Y := by
  classical
  apply Cubic.Ordered.invariant (fun i => (hx i).1) (fun i => ((hx i).correct ht).1)
    (fun i => (hx i).value)
  intro p b
  let j : Cubic.Ordered.Fiber p b := ⟨b.out,Quotient.out_eq b⟩
  have hh := Compensated.pile_all (X:=fun i : Cubic.Ordered.Fiber p b => X i.1)
    (Y:=fun i : Cubic.Ordered.Fiber p b => Y i.1)
    (fun i => hx i.1) Finset.univ ⟨j,Finset.mem_univ _⟩
  exact (hh.correct ht).2

open Cubic.Warm
variable {F₀ G₀ : Tap → Slot (ℕ → Ω)} {σ ρ g₀ H₀ : ℝ}

theorem AtProbes.surface (h : AtProbes P U v c F₀ G₀) (ht : d.Transports v)
    (hf : Cubic.Warm.Line (E:=Cubic.Warm.Fiber) ν₀ F₀)
    (ho : ∀ z, LongEntry W (G₀ (Cubic.Warm.sample z)).value 8 z σ ρ g₀)
    (hy : ∀ z, LongEntry W (G₀ (Cubic.Warm.sample z)).tangent 4 z σ ρ H₀) :
    Surface W F₀ σ ρ g₀ H₀ := by
  refine ⟨hf,fun z => ?_,fun z => G₀ (Cubic.Warm.sample z),fun z => (h _).value,hy,?_⟩
  · rw [(h (Cubic.Warm.sample z)).value]
    exact ho z
  intro α _ _ z
  exact Compensated.linear (fun i => h (Cubic.Warm.sample (z i))) ht

end MotionData
end Shot
end Gauge
end Critical.Shield.Method.Vary
