import Critical.TransitGateForward

/-! Accumulate the switch and travel costs along the first strip.
This propagation starts at the entrance and reaches the ordinary gauge. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateWaveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem forward (hf : r.Follows p)
    (hs : ∀ j < p.n, ∀ t ∈ p.arc j, Trajectory.Body.Safe (β/2) J (-t) (p.piece x j t))
    (hr : GateAt W φ m.half B R (-β*N) ζ E L x)
    (he : (p.n:ℝ)*(V*(N+1))+E ≤ D') :
    GateAt W φ m.half B R (-β*N) ζ ((p.n:ℝ)*(V*(N+1))+E) N (p.node x p.n) := by
  let C := V*(N+1)
  have hn := (h.have_gauges N le_rfl).some.pos
  have hc : 0 ≤ C := mul_nonneg h.nonneg (by linarith only [hn])
  have ha (j : ℕ) (hj : j ≤ p.n) :
      GateAt W φ m.half B R (-β*N) ζ ((j:ℝ)*C+E) (-p.time j) (p.node x j) := by
    induction j with
    | zero =>
      rw [p.start,neg_neg,p.initial,Nat.cast_zero,zero_mul,zero_add]
      exact hr
    | succ j ih =>
      have heq : ((j+1:ℕ):ℝ)*C+E = V*(N+1)+((j:ℝ)*C+E) := by
        rw [Nat.cast_succ]
        unfold C
        ring
      have hh : ((j+1:ℕ):ℝ)*C+E ≤ D' :=
        (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hc) le_rfl).trans he
      rw [heq] at hh ⊢
      have h₀ := ih (Nat.le_of_succ_le hj)
      rcases (p.le j).eq_or_lt with he'|hl
      · have ht := p.left x j
        rw [he',p.right] at ht
        rw [he',← ht] at h₀
        exact fun g => ⟨(h₀ g).1,(h₀ g).2.trans (le_add_of_nonneg_left hc)⟩
      let g := (h.have_gauges _ (at_stop hj)).some
      exact h.advance (h.arc hf hj) hl g (hs j hj) h₀ hh _ (right_mem_Ioc.mpr hl)
  have hh := ha p.n le_rfl
  rw [p.stop,neg_neg] at hh
  exact hh

end GateRules
end Critical.Shield.Method.Vary
