import Critical.TransitGateFirstPrice
import Critical.TransitGateBaseline

/-! The two readings at the first dyadic cut are obtained from the
same physical mesh, for the central and the displaced mass. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitGateCutPricesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {ρ : ℝ} {t : Launch W i b}
open Critical.Shooting

def CutPrices (J ρ u : ℝ) (rates : Contact.Rates) : Prop :=
  let v := p.installed f A z J
  ∀ᶠ i in Cutoff.approach u,
    p.AtCut f A z J ρ i (v.plan i).base ∧
    ∀ x l, l+1 = i.last →
      v.Launches φ W s.half.half m.half.half i x i.last B (Outer.threshold φ + 1) rates →
      p.Present f A i x l → p.AtCut f A z J ρ i x

theorem cut_prices (hd : d.s.β ≤ 10*s.δ)
    (hρ : 0 < ρ) (hr : ρ < r.c/2) (hβ : ρ < d.s.β/120)
    (hbox : Outer.threshold φ + 1 ≤ b.M)
    (hsize : ScanSize φ d.s.β rates b.B)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hj : b.M < J)
    (hwindows : ∀ᶠ N in atTop, GateWindow W φ m B J b.B N)
    (hsight : ∀ᶠ N in atTop, GateSight W φ m B J b.B N r)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hwide : p.FullTop f A z J u)
    (hA : 6*b.B ≤ A)
    (ctrl : Control W φ m 2 B J b.B A k)
    (hf : MeasuredFamily W φ m u B J A b f)
    (tests : p.SignalTests u J A f)
    (hstep : p.Reached u J A f)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i))
    (hstage : ∀ N ≥ scale k, GateStage W φ m B J b.B A (4+2*|u|) N r) :
    p.CutPrices f A z J ρ u rates := by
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
  filter_upwards [hf,tests,hstep,history,b.faces (Seed.copy W 0),
    Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    Cutoff.length_tendsto.eventually hg, entry_valid b s.beta hj u,
    Seed.terminal_clock (u := u),ht.eventually (eventually_gt_atTop (k+1)),
    ht'.eventually hg,ht'.eventually hv,hm.eventually hv,
    hm.eventually (eventually_ge_atTop (10/d.s.β)),
    (gate_limit u).eventually hsight,hm.eventually hsight,
    p.first_price f A z hd hβ hs hwindows data hwide] with
    i ⟨t,he,hm⟩ htest hstep hist hface hi hg he' hc hk ⟨w⟩ ⟨V,hV⟩ ⟨V',hV'⟩ hg₀ hs₁ hs₂ hprice
  change k+1 < i.last at hk
  have hk' : k < i.last := by omega
  have hn : 1 < i.last+1-k := by omega
  let g := p.run i hi hk'
  have hco := (htest hi hk' t he).course hi hk' (p.follows i hi hk')
    (hm.begins hg he') hc.2 hstage
  have he'' := scale_mono hk'.le
  have hst := hstage _ he''
  have ridge {N : ℝ} (v : Gauge W φ m B N) (hN : scale k ≤ N) : v.Ridge J b.B A :=
    ⟨b.pos.1,by linarith only [hA,b.pos.1],fun _ hx =>
      ctrl _ (hN.trans_eq (v.at_length _).symm) (v.valid hx)⟩
  constructor
  · obtain ⟨ha,hu⟩ := p.baseline f A (n:=1) hi hk' he (hstep hi hk' t he) hA ctrl
      hist.some hface (by omega)
    have h₀ := hco.first_lower hs₁ hs₂ hV hV' ha hρ hβ hst
      ((div_le_iff₀' s.beta).mp hg₀) hA hn (ridge (g.gauge _ hn) (i.stop_lower hi hk' hn)) hu
      w.canonical (ridge _ he'')
    exact hprice hi hk' t he _ (ha.domain (mem_singleton _)) (ha.first _ (mem_singleton _))
      w.canonical w.standard_canonical h₀
  intro x l hl hgo hp
  obtain ⟨t',he₁,ha⟩ := hp (by omega)
  obtain rfl := Option.some.inj (he₁.symm.trans he)
  have ha₀ := (ha hi hk').earlier (Nat.zero_le _)
  have hact := (top_active hgo hbox he').2
  have h₀ := hco.first_held hs₁ hV ha₀ hρ hβ hst hact hsize.2 w.canonical
  exact hprice hi hk' _ he x (ha₀.domain (mem_singleton _)) (ha₀.first _ (mem_singleton _))
    w.canonical w.standard_canonical h₀

end Batch
end Critical.Shield.Method.Vary
