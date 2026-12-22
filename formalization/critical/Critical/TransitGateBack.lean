import Critical.TransitGateStep

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateBackInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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



variable {D' ζ V E : ℝ}

namespace GateRules
variable (h : GateRules W φ m B J R N L ζ D' V r)
include h


theorem backward (hf : r.Follows p)
    (hs : ∀ j < p.n, ∀ t ∈ p.arc j, GateState W φ m B J R L (-t) (p.piece x j t))
    (hr : GateAt W φ m.half B R (-β*N) ζ E N (p.node x p.n))
    (he : (p.n:ℝ)*(V*(N+1))+E ≤ D') :
    GateAt W φ m.half B R (-β*N) ζ ((p.n:ℝ)*(V*(N+1))+E) L x := by
  let C := V*(N+1)
  have hn := (h.have_gauges N le_rfl).some.pos
  have hc : 0 ≤ C := mul_nonneg h.nonneg (by linarith only [hn])
  have ha (j : ℕ) (hj : j ≤ p.n) :
      GateAt W φ m.half B R (-β*N) ζ (((p.n-j:ℕ):ℝ)*C+E) (-p.time j) (p.node x j) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      rw [p.stop,neg_neg,Nat.sub_self,Nat.cast_zero,zero_mul,zero_add]
      exact hr
    | of_succ j hj ih =>
      have heq : ((p.n-j:ℕ):ℝ)*C+E = V*(N+1)+(((p.n-(j+1):ℕ):ℝ)*C+E) := by
        rw [show p.n-j = p.n-(j+1)+1 by omega,Nat.cast_succ]
        unfold C
        ring
      have hh : ((p.n-j:ℕ):ℝ)*C+E ≤ D' :=
        (add_le_add (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.sub_le _ _)) hc) le_rfl).trans he
      rw [heq] at hh ⊢
      have hl := h.step (h.arc hf hj) (hs j hj) ih (by linarith only [hh,h.nonneg])
        _ (left_mem_Icc.mpr (p.le _))
      rwa [p.left] at hl
  have hh := ha 0 (Nat.zero_le _)
  rw [p.start,neg_neg,p.initial,Nat.sub_zero] at hh
  exact hh

end GateRules
end Critical.Shield.Method.Vary

