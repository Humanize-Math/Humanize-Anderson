import Critical.TransitLevelEnds

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitLevelRangeBothInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


variable {p f A z} {C : ℝ}


theorem Travelled.along (h : p.Travelled f A z J C u) (hC : 0 < C)
    (h₀ : p.CentralGuard f A z J u) (hwide : p.FullTop f A z J u) :
    let v := p.installed f A z J
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ x l, j ≤ l → l < i.last →
      v.valid i x (l+1) → p.Present f A i x l →
      ∀ n, l+1 ≤ n → n ≤ i.last →
      Ends (d.s.β/2) (max C z.D) n (v.record i (v.plan i).base n) (v.record i x n) := by
  intro v
  obtain ⟨L,hL⟩ := eventually_atTop.mp (Propagation.guard hC r.power)
  filter_upwards [h,h.ends hC,h₀,p.clock_of_guard f A z (J:=J) u,
    eventually_ge_atTop k,eventually_ge_atTop L] with j h₁ h₂ h₃ h₄ hk hj
  filter_upwards [h₁,h₂,h₃,h₄,hwide,
    Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ))]
    with i h₁ h₂ h₃ h₄ hw hi
  intro x l hl hl' hv hp n hn hn'
  have hg := hL (l+1) (Nat.le_succ_of_le (hj.trans hl))
    (h₁ x l hl hl' hv hp x (.inr rfl)).2 n hn hn'
  obtain ⟨t,he,ha⟩ := hp hl'
  have ha₀ := (ha hi ((hk.trans hl).trans_lt hl')).earlier (Nat.zero_le _)
  have ht := (hw t he x (ha₀.domain (mem_singleton x)) (ha₀.first x (mem_singleton _))).2.2
  have hjn := (Nat.le_succ_of_le hl).trans hn
  have hleft := (h₃ n hjn hn').2
  have hright := h₄ x n hjn hn' hg (fun _ => ht)
  cases n with
  | zero => omega
  | succ n =>
    have hv' : v.valid i x (n+1) := fun m hm hlt => hv m (hn.trans hm) hlt
    have hp' : p.Present f A i x n :=
      fun _ => ⟨t,he,fun hi hk => (ha hi hk).earlier (by omega)⟩
    exact h₂ x n (by omega) hn' hv' hp' hleft hright

end Batch
end Critical.Shield.Method.Vary
