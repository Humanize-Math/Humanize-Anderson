import Critical.TransitResetJoin
import Critical.TransitResetArrive
import Critical.TransitBandEdges

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitResetEdgesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 840000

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

open MeanPath



variable {u U R T : ℝ} {e : TailRange} {rates : Contact.Rates}

def BandSides (u J R U : ℝ) : Prop :=
  let v := p.installed f A z J
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, (v.plan i).Ready →
      ∀ l, j ≤ l → l < i.last →
        (∀ n, l < n → n < i.last → ∀ a : ℝ, |a| ≤ U → |v.measuredShift i a n| ≤ 2*U+1) →
        (∀ n, l ≤ n → n < i.last → ∀ a : ℝ, |a| ≤ U →
          p.Cleared z J i ((v.plan i).base+i.width*a) n) →
        ∀ a : ℝ, |a| ≤ U →
          let x := (v.plan i).base+i.width*a
          v.LooseSide φ W d B s m R i x l

variable {p f A z}

theorem BandSides.edges (h : p.BandSides f A z u J R U)
    (hs : p.RetainedSites f A u J) (ha : p.Accepted f A z u U J)
    {C : ℝ} (hc : 0 ≤ C)
    (hreal : ∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z),
      LawRays W φ m B J b.B N Z C α r) :
    p.BandEdges f A z u J R U := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hreal
  refine ⟨C + 33*r.K,by linarith only [hc,r.size],?_⟩
  filter_upwards [h,ha,eventually_ge_atTop k,
    scale_tendsto.eventually (eventually_ge_atTop N),
    scale_tendsto.eventually (eventually_ge_atTop (1:ℝ))] with j h₁ h₂ hk hsize hpos
  filter_upwards [h₁,h₂,hs,Cutoff.length_tendsto.eventually (eventually_ge_atTop 1)]
    with i hside hac hkeep hi
  intro hv l hj hl hprev hclear a ha x
  refine ⟨hside hv l hj hl hprev hclear a ha,?_⟩
  obtain ⟨hx,t,he,harr⟩ := hac l hj hl hprev a ha
  have hkl := hk.trans hj
  have hki := hkl.trans_lt hl
  refine p.law_resets f A z hi hkl hl hx (hclear _ le_rfl hl a ha)
    (fun h => hclear _ (Nat.le_succ _) h a ha) ?_ (hpos.trans (scale_mono hj)) hc
      (hN _ (hsize.trans (scale_mono hj)))
  intro g n hn hn'
  exact hkeep hi hki t he n hn' x ((harr hi hki).earlier hn)

end Batch
end Critical.Shield.Method.Vary
