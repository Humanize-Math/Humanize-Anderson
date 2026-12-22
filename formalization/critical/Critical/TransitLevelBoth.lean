import Critical.TransitLevelTravel
import Critical.AlarmBridgeCurve

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitLevelBothInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def Travelled (J C u : ℝ) : Prop :=
  let v := p.installed f A z J
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ x l, j ≤ l → l < i.last →
    v.valid i x (l+1) → p.Present f A i x l →
    ∀ a, a = (v.plan i).base ∨ a = x →
      v.SuffixAdj i a (l+1) r.outerCost r.δ r.c ∧
        v.Propagation C r.δ i a (l+1)

theorem travelled (hr : r.δ < 1/4) (hd : d.s.β ≤ 10*s.δ)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hj : b.M < J) (hA : 6*b.B ≤ A)
    (ctrl : Control W φ m 2 B J b.B A k)
    (hf : MeasuredFamily W φ m u B J A b f)
    (tests : p.SignalTests u J A f)
    (hstep : p.Reached u J A f)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i))
    (hstage : ∀ N ≥ scale k, GateStage W φ m B J b.B A (4+2*|u|) N r)
    (hreads : p.RetainedReads f A u)
    (htop : p.TopRead f A z u 1 J) (hp : p.OuterReads f A u J) :
    ∃ C : ℝ, 0 < C ∧ p.Travelled f A z J C u := by
  let v := p.installed f A z J
  obtain ⟨C,hC,hprop⟩ := suffix_propagation v u r.outer_one r.power hr r.rate
  refine ⟨C,hC,?_⟩
  have hc := p.suffix_central f A z hd hs hj hA ctrl hf tests hstep history hstage hreads htop
  filter_upwards [hprop,hc,p.suffix_displaced f A z hreads hp] with j h₁ h₂ h₃
  filter_upwards [h₁,h₂,h₃] with i h₁ h₂ h₃
  intro x l hl hl' hv hx a ha
  have had : v.SuffixAdj i a (l+1) r.outerCost r.δ r.c := by
    rcases ha with rfl|rfl
    · exact fun n hn hn' => h₂ n (hl.trans (Nat.le_of_succ_le hn)) hn'
    exact h₃ _ _ hl hl' hv hx
  exact ⟨had,h₁ _ _ (Nat.le_succ_of_le hl) had⟩

end Batch
end Critical.Shield.Method.Vary
