import Critical.TransitGateCentralGuard
import Critical.TransitGateCentral
import Critical.TransitGateSmall

/-! The reference endpoint at each interface lies in the prescribed band.
It supplies the reference value, independently of the displaced trajectory. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitGateCentralReadInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def CentralRead (J ρ u : ℝ) : Prop :=
  let v := p.installed f A z J
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ l, j ≤ l → l < i.last →
    let p₀ := v.record i (v.plan i).base
    let y := v.point (l+1) (p₀ (l+1))
    v.ShortClock y ∧ v.Started φ W d B s m ((3/2)*b.B) y l ∧
      |v.localMean φ W d B s m l (p₀ l) -
        v.physicalMean φ W d B s m (v.radialChoice d B s) l y.i y.G y.c| ≤
          Real.exp (-ρ*scale l)/4

theorem central_read (hd : d.s.β ≤ 10*s.δ)
    (hρ : 0 < ρ) (hr : ρ < r.c/2) (hβ : ρ < d.s.β/120)
    (hguard : p.CentralGuard f A z J u)
    (hstd : p.Standard)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hj : b.M < J)
    (hwindows : ∀ᶠ N in atTop, GateWindow W φ m B J b.B N)
    (hsight : ∀ᶠ N in atTop, GateSight W φ m B J b.B N r)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hA : 6*b.B ≤ A)
    (ctrl : Control W φ m 2 B J b.B A k)
    (hf : MeasuredFamily W φ m u B J A b f)
    (tests : p.SignalTests u J A f)
    (hstep : p.Reached u J A f)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i))
    (hstage : ∀ N ≥ scale k, GateStage W φ m B J b.B A (4+2*|u|) N r) :
    p.CentralRead f A z J ρ u := by
  let v := p.installed f A z J
  have ht : Tendsto Cutoff.last (Cutoff.approach u) atTop := (v.model φ (Seed.copy W 0)).diverges
  have ht' := scale_tendsto.comp ht
  have hm : Tendsto (fun i : Cutoff => i.stopLength 2) (Cutoff.approach u) atTop := by
    refine scale_tendsto.comp (show Tendsto (fun i : Cutoff => i.last-1) (Cutoff.approach u) atTop from
      tendsto_atTop.2 fun n => ?_)
    filter_upwards [ht.eventually (eventually_ge_atTop (n+1))] with i hi
    change n ≤ i.last - 1
    omega
  have hg := gate_gauges m hd hs
  have hv := gate_reserve r s.beta hρ hr hβ
  have hd' := gate_budget_decay r s.beta hρ (by linarith only [hr,hρ]) hβ
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp
    ((p.held_start f A z hs data hwindows b.pos.1 hd hβ).and (scale_tendsto.eventually hd'))
  filter_upwards [hguard,eventually_gt_atTop k,eventually_ge_atTop j₀] with j hguard hk hj₀
  filter_upwards [hf,tests,hstep,history,b.faces (Seed.copy W 0),
    Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    Cutoff.length_tendsto.eventually hg, entry_valid b s.beta hj u,
    Seed.terminal_clock (u := u),hm.eventually hv,
    (gate_limit u).eventually hsight,hm.eventually hsight,hguard] with
    i ⟨t,he,hm⟩ htest hstep hist hface hi hg he' hc ⟨V,hV⟩ hs₁ hs₂ hguard
  intro l hl hl' p₀ y
  have hk' : k < i.last := (hk.trans_le hl).trans hl'
  have hco := (htest hi hk' t he).course hi hk' (p.follows i hi hk')
    (hm.begins hg he') hc.2 hstage
  obtain ⟨hvalue,hdecay⟩ := h₀ l (hj₀.trans hl)
  have hh := p.central_strip f A z hi (hk.trans_le hl) hl' he (hstep hi hk' t he)
    hA ctrl hist.some hface hstd hco hρ hβ hdecay hV hs₁ hs₂
  obtain ⟨heq,hclock⟩ := hguard (l+1) (Nat.le_succ_of_le hl) hl'
  refine ⟨hclock,?_⟩
  dsimp only [y,p₀,v]
  rw [heq] at hclock ⊢
  exact hvalue (scale_mono (Nat.le_succ l)) (by rw [scale_succ,mul_comm]) hh hclock

end Batch
end Critical.Shield.Method.Vary
