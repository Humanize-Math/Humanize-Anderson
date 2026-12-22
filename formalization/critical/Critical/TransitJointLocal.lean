import Critical.TransitJointAligned
import Critical.TransitGateWhile
import Critical.TransitGuardContinue

/-! Estimates for a single record on an arbitrary bounded displacement
window, ready for taking a product of the two cutoff filters. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitJointLocalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def JointRecord (J u U : ℝ) : Prop :=
  let v := p.installed f A z J
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ a : ℝ, |a| ≤ U →
      let w := v.record i ((v.plan i).base+i.width*a)
      let y := v.point (j+1) (w (j+1))
      v.ShortClock y ∧ v.Started φ W d B s m ((3/2)*b.B) y j ∧
        v.LowError φ W d B s m w j

variable {p f A z}

theorem WhileLow.record (h : p.WhileLow f A z u J ((3/2)*b.B) U)
    (hstd : p.Standard)
    (hA : 6*b.B ≤ A) (ctrl : Control W φ m 2 B J b.B A k)
    (hstage : ∀ N ≥ scale k, GateStage W φ m B J b.B A H N r)
    (hf : MeasuredFamily W φ m u B J A b f)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i))
    (hU : 0 < U) (hv : p.Visible f A z u U J) (hac : p.Accepted f A z u U J)
    (hr : p.LowRead f A z J (8*(2*z.σ)) u) (hc : p.Changes f A z u J U) :
    p.JointRecord f A z J u U := by
  let v := p.installed f A z J
  filter_upwards [h,eventually_gt_atTop k,hv,hac,hr,hc,p.clock_of_guard f A z u,
    Paths.continue_all (by norm_num : (0:ℝ) < 7)
      (show 0 < v.η from z.pos) (show 0 < v.massRate from z.decay) hU.le] with
      j hj hk h₀ h₁ h₂ h₃ h₄ hs
  have hlast := ((v.model φ (Seed.copy W 0)).diverges (u := u)).eventually
    (eventually_gt_atTop (j+1))
  filter_upwards [hj,hf,history,b.faces (Seed.copy W 0),
    Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    h₀,h₁,h₂,h₃,h₄,hlast] with i h ⟨t,he,_⟩ hist hface hi hv hac hread hshift hclock hl
  change j+1 < i.last at hl
  have hv' : j < i.last := lt_trans (Nat.lt_succ_self j) hl
  have hready := hist.some.ready hface
  have init (a : ℝ) (ha : |a| ≤ U) : |v.measuredShift i a i.last| ≤ U := by
    rwa [Chart.measuredShift,if_neg (lt_irrefl _)]
  have hu := hs i.last hv'.le (v.measuredShift i) init (hshift hready)
  have hprev (n) (hn : j < n) (hl : n < i.last) := hu n hn.le hl.le
  obtain ⟨hp,hg,_⟩ := hv j le_rfl hv' hprev
  have hclear (n) (hn : j ≤ n) (ht : n < i.last) (a) (ha : |a| ≤ U) :=
    (hp n hn ht a ha).1
  have hh := h hready j le_rfl hv' hprev hclear
  have hlow := p.propagate_low f A z hi hk hv' he hstd hist.some hface hA ctrl
    (hstage _ (scale_mono hk.le)) hU (fun a ha => (hclear j le_rfl hv' a ha).1)
    (fun a ha h => (hh a ha h).2)
  intro a ha w y
  let x := (v.plan i).base+i.width*a
  have hpt : p.Present f A i x j := fun _ => (hac j le_rfl hv' hprev a ha).2
  have hs' := hclock x (j+1) (Nat.le_succ j) hl.le
    (hg (j+1) (Nat.le_succ j) hl.le a ha) (fun h => (hl.ne h).elim)
  obtain ⟨hstart,hprice,_⟩ := hread x j le_rfl hv' hpt (hlow a ha)
    (fun hu => hclear _ (Nat.le_succ _) hu a ha) hs'
  exact ⟨hs',hstart,hprice⟩

end Batch
end Critical.Shield.Method.Vary
