import Critical.TransitGateLow
import Critical.TransitGateCentralRead

/-! All physical readings needed for the bounded continuation while the
last accepted value remains small. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitGateLowReadInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def LowRead (J ρ u : ℝ) : Prop :=
  let v := p.installed f A z J
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ x l, j ≤ l → l < i.last →
    p.Present f A i x l → p.Low A b.B i x l →
    (l+1 < i.last → p.Cleared z J i x (l+1)) →
    let y := v.point (l+1) (v.record i x (l+1))
    v.ShortClock y →
      v.Started φ W d B s m ((3/2)*b.B) y l ∧
      |v.localMean φ W d B s m l (v.record i x l) -
        v.physicalMean φ W d B s m (v.radialChoice d B s) l y.i y.G y.c| ≤
          Real.exp (-ρ*scale l)/4 ∧
      (l+1 = i.last → p.AtCut f A z J ρ i x)

theorem low_read (hd : d.s.β ≤ 10*s.δ)
    (hρ : 0 < ρ) (hr : ρ < r.c/2) (hβ : ρ < d.s.β/120)
    (hstd : p.Standard)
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
    (hstage : ∀ N ≥ scale k, GateStage W φ m B J b.B A (4+2*|u|) N r) :
    p.LowRead f A z J ρ u := by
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
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop j₀] with j hk hj₀
  filter_upwards [hf,tests,hwide,
    Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    Cutoff.length_tendsto.eventually hg, entry_valid b s.beta hj u,
    Seed.terminal_clock (u := u),
    ht'.eventually hg,ht'.eventually hv,hm.eventually hv,
    hm.eventually (eventually_ge_atTop (10/d.s.β)),
    (gate_limit u).eventually hsight,hm.eventually hsight,
    p.first_price f A z hd hβ hs hwindows data hwide] with
    i ⟨t,he,hm⟩ htest htop hi hg he' hc ⟨w⟩ ⟨V,hV⟩ ⟨V',hV'⟩ hg₀ hs₁ hs₂ hprice
  intro x l hl hl' hp hx hcleared y hclock
  have hkl := hk.trans hl
  have hk' : k < i.last := hkl.trans_lt hl'
  have hco := (htest hi hk' t he).course hi hk' (p.follows i hi hk')
    (hm.begins hg he') hc.2 hstage
  obtain ⟨hvalue,hdecay⟩ := h₀ l (hj₀.trans hl)
  obtain ⟨t',he₁,ha⟩ := hp (by omega)
  obtain rfl := Option.some.inj (he₁.symm.trans he)
  have harr := ha hi hk'
  have ha₀ := harr.earlier (Nat.zero_le _)
  have hdom := ha₀.domain (mem_singleton x)
  have hfirst := ha₀.first x (mem_singleton _)
  obtain ⟨hh,hcut⟩ := p.low_strip f A z hi hkl hl' hA ctrl hstd hco hρ hβ hdecay
    hV' hV hs₁ hs₂ (hstage _ (scale_mono hk'.le)) ((div_le_iff₀' s.beta).mp hg₀) harr hx
  have heq : y = record (scale_pos (l+1)) (p.vertexState i x (l+1)) := by
    rcases Nat.eq_or_lt_of_le hl' with h|h
    · obtain ⟨hsafe,hsz,_⟩ := htop _ he x hdom hfirst
      dsimp only [y,v]
      rw [show l+1=i.last from h]
      exact p.top_represents f A z hi hk' hsafe hsz
    exact p.vertex_record f A z hi (Nat.le_succ_of_le hkl) h (hcleared h).1
  rw [heq] at hclock ⊢
  obtain ⟨ha',hb'⟩ := hvalue (scale_mono (Nat.le_succ l)) (by rw [scale_succ,mul_comm]) hh hclock
  exact ⟨ha',hb',fun h => hprice hi hk' _ he x hdom hfirst
    w.canonical w.standard_canonical (hcut h w.canonical)⟩

end Batch
end Critical.Shield.Method.Vary
