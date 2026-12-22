import Critical.TransitArcFast
import Critical.TransitArcProduct

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitArcJointInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {p f A z}

theorem PairedStrips.joint (h : p.PairedStrips f A z J u K δ (24*κ))
    (hK : 1 ≤ K) (hδ : 0 < δ) (hk : 0 < κ)
    (hU : 0 < U) (hp : (p.installed f A z J).SinglePath u)
    (hb : p.BandRegistered f A z J u U)
    (hm : p.JointRecord f A z J u U) (ha : p.DualReach f A z J κ)
    (hacc : (p.installed f A z J).Accurate φ W d B s m u U)
    (hseg : ∀ᶠ j in atTop, (p.installed f A z J).EndSegments φ W d B s m J (4*(2*b.B)) j) :
    let v := p.installed f A z J
    v.JointAt φ (Seed.copy W 0) u U v.massRate (v.physicalDirections φ W d B s m
      (v.radialChoice d B s) (v.dualAlign φ W d B s m J (4*(2*b.B)))) := by
  let v := p.installed f A z J
  let r := v.jointRate d
  let a₀ := v.dualAlign φ W d B s m J (4*(2*b.B))
  let c := min v.massRate (r/4)
  have hσ : 0 < v.massRate := z.decay
  have hr : 0 < r := v.jointRate_pos d hσ s.beta
  have hh : r ≤ d.s.β/1000 := min_le_right _ _
  have hs : 20*r ≤ 1 := by linarith only [hh,s.short]
  have hc : 2*c < r := by
    linarith only [hr,show c ≤ r/4 from min_le_right _ _]
  have hC := zero_lt_one.trans_le (Seed.View.one s.half)
  have hstep := interval_step (δ := δ) (κ := 24*κ) a₀ hσ hseg hK hr hs hC hc
  have hi := coupled_intervals hk (hm.paired hU hp ha)
  have hf : Tendsto Prod.fst (Cutoff.approach u ×ˢ Cutoff.approach u)
      (Cutoff.approach u) := tendsto_fst
  have hs' : Tendsto Prod.snd (Cutoff.approach u ×ˢ Cutoff.approach u)
      (Cutoff.approach u) := tendsto_snd
  refine ⟨K,δ,v.η,24*κ,c,hK,hδ,z.pos,by positivity,lt_min hσ (by positivity),min_le_left _ _,?_⟩
  filter_upwards [h.product hU hp hb,hi,hstep,hacc.facts hp hU] with j hj hi hstep hfact
  filter_upwards [hj,hi,hf.eventually hfact,hs'.eventually hfact] with t hsides hi h₀ h₂
  intro a a' hx₀ hx₁
  exact hstep (h₀ a hx₀) (h₂ a' hx₁) (hsides a a' hx₀ hx₁) (hi a a' hx₀ hx₁)

end Batch
end Critical.Shield.Method.Vary
