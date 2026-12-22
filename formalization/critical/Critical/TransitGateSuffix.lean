import Critical.TransitGateSmall
import Critical.TransitGateNext
import Critical.TransitGateSecondUpper
import Critical.TransitGateCutPrices

/-! The displaced lower reading also holds across the two partial strips. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitGateSuffixInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def Suffix (J ρ u : ℝ) (rates : Contact.Rates) : Prop :=
  let v := p.installed f A z J
  ∀ᶠ i in Cutoff.approach u, ∀ x l, k ≤ l → l+1 = i.last →
    v.Launches φ W s.half.half m.half.half i x i.last B (Outer.threshold φ + 1) rates →
    p.Present f A i x l →
    let y := v.point i.last (v.record i x i.last)
    v.ShortClock y →
      v.Started φ W d B s m ((3/2)*b.B) y l ∧
      |v.localMean φ W d B s m l (v.record i x l) -
        v.physicalMean φ W d B s m (v.radialChoice d B s) l y.i y.G y.c| ≤
          Real.exp (-ρ*scale l)

theorem suffix (hd : d.s.β ≤ 10*s.δ) (hb : 2*d.s.β ≤ 1)
    (hρ : 0 < ρ) (hr : ρ < r.c/2) (hβ : ρ < d.s.β/120)
    (hbox : Outer.threshold φ + 1 ≤ b.M)
    (hsize : ScanSize φ d.s.β rates b.B)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hj : b.M < J)
    (hwindows : ∀ᶠ N in atTop, GateWindow W φ m B J b.B N)
    (hhalf : ∀ᶠ N in atTop, GateWindow W φ m.half B J b.B N)
    (hsight : ∀ᶠ N in atTop, GateSight W φ m B J b.B N r ∧ GateSight W φ m.half B J b.B N r)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hwide : p.FullTop f A z J u)
    (hf : MeasuredFamily W φ m u B J A b f)
    (tests : p.SignalTests u J A f)
    (hstd : p.Standard)
    (hstage : ∀ N ≥ scale k, GateStage W φ m B J b.B A (4+2*|u|) N r) :
    p.Suffix f A z J ρ u rates := by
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
  have hv' := gate_reserve r s.half.beta (half_pos hρ) (by linarith only [hr,hρ])
    (by linarith only [hβ])
  have hn := narrow_eventually r s.half.beta (by linarith only [hb,s.beta]) (4+2*|u|)
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (p.held_start f A z hs data hwindows b.pos.1 hd hβ)
  filter_upwards [hf,tests,hwide,
    Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    Cutoff.length_tendsto.eventually hg, entry_valid b s.beta hj u,
    Seed.terminal_clock (u := u),ht.eventually (eventually_gt_atTop j₀),
    ht'.eventually hv',hm.eventually hv,ht'.eventually hhalf,
    (gate_limit u).eventually hsight,hm.eventually hsight,ht'.eventually hsight,
    (gate_limit u).eventually hn] with
    i ⟨t,he,hm⟩ htest htop hi hg he' hc hj₀ ⟨V,hV⟩ ⟨V',hV'⟩ hw hs₁ hs₂ hs₃ hnar
  intro x l hkl hl hgo hp y hshort
  change j₀ < i.last at hj₀
  have hk : k < i.last := by omega
  have hn : 1 < i.last+1-k := by omega
  have hco := (htest hi hk t he).course hi hk (p.follows i hi hk) (hm.begins hg he') hc.2 hstage
  obtain ⟨t',he₁,ha⟩ := hp (by omega)
  obtain rfl := Option.some.inj (he₁.symm.trans he)
  have ha₁ := ha hi hk
  rw [show i.last-l=1 by omega] at ha₁
  have ha₀ := ha₁.earlier (Nat.zero_le _)
  have hact := (top_active hgo hbox he').2
  obtain ⟨ξ,hξ,hread⟩ := hco.cut_target hs₁.2 hs₃.2 hnar hw hV ha₀ (half_pos hρ) hn hact hsize.2
  have hheld := hco.second_upper hs₁.1 hs₂.1 hV' ha₁ hρ hβ hn hξ hread
  have hnext := p.held_next f A z hi hkl hl hstd hco hn ha₁ hheld
  obtain ⟨hsafe,hm',_⟩ := htop _ he x (ha₀.domain (mem_singleton _)) (ha₀.first _ (mem_singleton _))
  have heq := p.top_represents f A z hi hk hsafe hm'
  dsimp only [y] at hshort ⊢
  rw [heq] at hshort ⊢
  have h₁ : scale l ≤ scale i.last := scale_mono (by omega)
  have h₂ : scale i.last ≤ 2*scale l := by rw [← hl,scale_succ,mul_comm]
  obtain ⟨hstart,hprice⟩ := h₀ l (by omega) h₁ h₂ hnext hshort
  exact ⟨hstart,hprice.trans (div_le_self (Real.exp_pos _).le (by norm_num))⟩

end Batch
end Critical.Shield.Method.Vary
