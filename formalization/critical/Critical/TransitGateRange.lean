import Critical.TransitGateWave

/-! Propagation on any consecutive block of arcs for one fixed observation time.
The two partial strips can share the endpoint without charging an extra jump. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateRangeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
  {U : ℝ} {p : StripChain State (-U) (-K)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}



variable {D' ζ V E : ℝ}


namespace GateRules
variable (h : GateRules W φ m B J R N L ζ D' V r)
include h

theorem run_forward (hab : i ≤ j)
    (hf : ∀ l, i ≤ l → l < j → GateArc W φ m B J R N L V p l)
    (hs : ∀ l, i ≤ l → l < j → ∀ t ∈ p.arc l, Trajectory.Body.Safe (β/2) J (-t) (p.piece x l t))
    (hr : GateAt W φ m.half B R (-β*N) ζ E (-p.time i) (p.node x i))
    (he : ((j-i:ℕ):ℝ)*(V*(N+1))+E ≤ D') :
    GateAt W φ m.half B R (-β*N) ζ (((j-i:ℕ):ℝ)*(V*(N+1))+E) (-p.time j) (p.node x j) := by
  let C := V*(N+1)
  have hn := (h.have_gauges N le_rfl).some.pos
  have hc : 0 ≤ C := mul_nonneg h.nonneg (by linarith only [hn])
  have ha (l : ℕ) (hl : i ≤ l) (hl' : l ≤ j) :
      GateAt W φ m.half B R (-β*N) ζ (((l-i:ℕ):ℝ)*C+E) (-p.time l) (p.node x l) := by
    induction l, hl using Nat.le_induction with
    | base =>
      rw [Nat.sub_self,Nat.cast_zero,zero_mul,zero_add]
      exact hr
    | succ l hl ih =>
      have heq : ((l+1-i:ℕ):ℝ)*C+E = V*(N+1)+(((l-i:ℕ):ℝ)*C+E) := by
        rw [show l+1-i=l-i+1 by omega,Nat.cast_succ]
        unfold C
        ring
      have hh : ((l+1-i:ℕ):ℝ)*C+E ≤ D' :=
        (add_le_add (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.sub_le_sub_right hl' i)) hc) le_rfl).trans he
      rw [heq] at hh ⊢
      have h₀ := ih (Nat.le_of_succ_le hl')
      rcases (p.le l).eq_or_lt with he'|hlt
      · have ht := p.left x l
        rw [he',p.right] at ht
        rw [he',← ht] at h₀
        exact fun g => ⟨(h₀ g).1,(h₀ g).2.trans (le_add_of_nonneg_left hc)⟩
      have h₁ := hf l hl hl'
      let g := (h.have_gauges _ h₁.bottom).some
      exact h.advance h₁ hlt g (hs l hl hl') h₀ hh _ (right_mem_Ioc.mpr hlt)
  exact ha j hab le_rfl

theorem run_backward (hab : i ≤ j)
    (hf : ∀ l, i ≤ l → l < j → GateArc W φ m B J R N L V p l)
    (hs : ∀ l, i ≤ l → l < j → ∀ t ∈ p.arc l, GateState W φ m B J R U (-t) (p.piece x l t))
    (hr : GateAt W φ m.half B R (-β*N) ζ E (-p.time j) (p.node x j))
    (he : ((j-i:ℕ):ℝ)*(V*(N+1))+E ≤ D') :
    GateAt W φ m.half B R (-β*N) ζ (((j-i:ℕ):ℝ)*(V*(N+1))+E) (-p.time i) (p.node x i) := by
  let C := V*(N+1)
  have hn := (h.have_gauges N le_rfl).some.pos
  have hc : 0 ≤ C := mul_nonneg h.nonneg (by linarith only [hn])
  have ha (l : ℕ) (hl : l ≤ j) (hl' : i ≤ l) :
      GateAt W φ m.half B R (-β*N) ζ (((j-l:ℕ):ℝ)*C+E) (-p.time l) (p.node x l) := by
    induction hl using Nat.decreasingInduction with
    | self =>
      rw [Nat.sub_self,Nat.cast_zero,zero_mul,zero_add]
      exact hr
    | of_succ l hl ih =>
      have heq : ((j-l:ℕ):ℝ)*C+E = V*(N+1)+(((j-(l+1):ℕ):ℝ)*C+E) := by
        rw [show j-l = j-(l+1)+1 by omega,Nat.cast_succ]
        unfold C
        ring
      have hh : ((j-l:ℕ):ℝ)*C+E ≤ D' :=
        (add_le_add (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.sub_le_sub_left hl' j)) hc) le_rfl).trans he
      rw [heq] at hh ⊢
      have hx := h.step (hf l hl' hl) (hs l hl' hl) (ih (Nat.le_succ_of_le hl'))
        (by linarith only [hh,h.nonneg]) _ (left_mem_Icc.mpr (p.le _))
      rwa [p.left] at hx
  exact ha i hab le_rfl

end GateRules
end Critical.Shield.Method.Vary
