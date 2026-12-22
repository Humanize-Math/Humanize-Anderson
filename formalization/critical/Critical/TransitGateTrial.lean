import Critical.TransitGatePropagate
import Critical.TransitResetEdges

/-! Continuation in the displacement applies to all accepted shots, even
when only the previous levels have a scaled mass bound. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitGateTrialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000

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




variable {rates : Contact.Rates} {u : ℝ}


variable {e : TailRange}

variable {H ρ : ℝ} {t : Launch W i b}
open Critical.Shooting


variable {R U : ℝ}

def WhileLow (u J R U : ℝ) : Prop :=
  let v := p.installed f A z J
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, (v.plan i).Ready →
      ∀ l, j ≤ l → l < i.last →
        (∀ n, l < n → n < i.last → ∀ a : ℝ, |a| ≤ U → |v.measuredShift i a n| ≤ 2*U+1) →
        (∀ n, l ≤ n → n < i.last → ∀ a : ℝ, |a| ≤ U →
          p.Cleared z J i ((v.plan i).base+i.width*a) n) →
        ∀ a : ℝ, |a| ≤ U →
          let x := (v.plan i).base+i.width*a
          p.Low A b.B i x l → v.LooseSide φ W d B s m R i x l ∧
          |v.localMean φ W d B s m l (v.record i x l) -
            v.localMean φ W d B s m l (v.record i (v.plan i).base l)| ≤ 1


variable {p f A z}

theorem WhileLow.sides (h : p.WhileLow f A z u J R U)
    (hstd : p.Standard)
    (hA : 6*b.B ≤ A) (ctrl : Control W φ m 2 B J b.B A k)
    (hstage : ∀ N ≥ scale k, GateStage W φ m B J b.B A H N r)
    (hf : MeasuredFamily W φ m u B J A b f)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i))
    (hU : 0 < U) :
    p.BandSides f A z u J R U := by
  filter_upwards [h,eventually_gt_atTop k] with j hj hk
  filter_upwards [hj,hf,history,b.faces (Seed.copy W 0),
    Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ))] with i
    h ⟨t,he,_⟩ hist hface hi
  intro hr l hl hv hprev hclear a ha x
  have hh := h hr l hl hv hprev hclear
  have hkl := hk.trans_le hl
  have hlow := p.propagate_low f A z hi hkl hv he hstd hist.some hface hA ctrl
    (hstage _ (scale_mono hkl.le)) hU (fun a ha => (hclear l le_rfl hv a ha).1)
    (fun a ha h => (hh a ha h).2)
  exact (hh a ha (hlow a ha)).1

end Batch
end Critical.Shield.Method.Vary
