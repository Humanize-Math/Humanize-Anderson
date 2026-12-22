import Critical.TransitArcPaired

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitArcFastInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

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


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

variable {p f A z} {C : ℝ}

theorem PairedStrips.fast (h : p.PairedStrips f A z J u K δ κ)
    (hK : 1 ≤ K) (hδ : 0 < δ) (hk : 0 < κ)
    (hb : p.BaseRegistered f A z J u) (ht : p.InitialSweep f A z J u κ)
    (hw : p.Travelled f A z J C u) (hC : 0 < C)
    (hg : p.CentralGuard f A z J u) (hwide : p.FullTop f A z J u) :
    p.FastControl f A z J u κ := by
  let v := p.installed f A z J
  have hD : 0 < max C z.D := hC.trans_le (le_max_left _ _)
  filter_upwards [hb,h _ hD,hw.along hC hg hwide,eventually_ge_atTop k,
    Comparison.backward hK hδ hk] with j h₂ ⟨S,hS,hcomp⟩ h₃ hk hback
  filter_upwards [h₂,hS,h₃,ht _ hD,Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ))]
    with i hb hSi h₃ ht hi
  intro _ x l hl hl' hv hx
  let w := v.record i (v.plan i).base
  let y := v.record i x
  have he := h₃ x l hl hl' hv hx
  have hki := (hk.trans hl).trans_lt hl'
  refine hback (l+1) i.last (Nat.le_succ_of_le hl) hl'
    (fun n => firstChange n (w n) (y n)) (fun n => secondChange (w n) (y n)) ?_ ?_
  · have hb' : p.Present f A i (v.plan i).base l := (hb _ hl hl').2
    obtain ⟨t,he₁,ha⟩ := hb' hl'
    obtain ⟨t',he₂,hx⟩ := hx hl'
    have hte : t' = t := Option.some.inj (he₂.symm.trans he₁)
    subst t'
    have ha' := ha hi hki
    have hx' := hx hi hki
    exact ht t he₁ _ (ha'.domain (mem_singleton _)) (ha'.first _ (mem_singleton _))
      _ (hx'.domain (mem_singleton _)) (hx'.first _ (mem_singleton _)) (he _ hl' le_rfl)
  intro n hn hn'
  have hjn := (Nat.le_succ_of_le hl).trans hn
  exact hcomp i hSi i hSi _ x n hjn hn' hn' (hb n hjn hn')
    (p.displaced_registered f A z hl' hv hx hn) (he n hn hn'.le)
    (he (n+1) (Nat.le_succ_of_le hn) hn')

end Batch
end Critical.Shield.Method.Vary
