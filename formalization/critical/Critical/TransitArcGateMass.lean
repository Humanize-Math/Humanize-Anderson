import Critical.TransitArcEarlyMass
import Critical.TransitArcKeep

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance massArcWindowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}



variable {V L' : ℝ}

def GateMassInterval (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J V M R : ℝ) : Prop :=
  ∀ {L L' : ℝ} {x z : State}, GateState W φ m B J V L M x →
    GateState W φ m B J V L' M z → L ≤ 2*M → L' ≤ 2*M → x.2 = z.2 →
    ∀ c ∈ Icc x.1 z.1, ∀ y ≤ -(2*β)*M, ∀ g : Gauge W φ m.half B M,
      Through (g.sample (c,x.2)) P y R

theorem gate_mass_intervals (m : Method q.setup) (d : Family m)
    (norms : Collar.normalized m) (hh : 103 < m.H) (hb : 0 < B)
    (hδ : q.δ ≤ 4*β) (hu : 2*β ≤ 1) (hβ : 2*β ≤ 1/100000000)
    (hT : TalentiSharpSobolev4) (hc : OffBall.Clipping W φ 64 B)
    (hc' : OffBall.Clipping W φ (|(doubleMethod m hu).badRate|+12) B)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hg' : ∀ᶠ M in atTop, Nonempty (Gauge W φ m.half B M))
    (hg'' : ∀ᶠ M in atTop, Nonempty (Gauge W φ (doubleMethod m hu) B M))
    (V : ℝ) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ M in atTop,
      GateMassBound W φ m B J V M ∧ GateMassInterval W φ m B J V M R := by
  let e := doubleMethod m hu
  have d' : Family e := ⟨d.d,d.u,d.pos,d.probes⟩
  have hd : (earlierPlan q (show 0 < 2*β from mul_pos (by norm_num) q.beta) hu).δ ≤
      2*(2*β) := by
    change q.δ ≤ _
    linarith only [hδ]
  filter_upwards [eventually_gt_atTop (9*V/2+1),
    Gauge.response W φ e d' norms hh hb hd hβ hT hc hc'] with R hR hr
  filter_upwards [hr] with J hJ
  obtain ⟨A,hA,hJ⟩ := hJ
  filter_upwards [hg,hg',hg'',hJ,earlier_price q.beta R,
    tie_eventually W φ e 2 B J d'.profiles,eventually_ge_atTop ((2*Real.pi)^2),
    eventually_ge_atTop (2*R*(2*Real.pi)^2)]
    with M hv hg₀ hf h₀ hp ht hn hn'
  obtain ⟨v⟩ := hv
  obtain ⟨g⟩ := hg₀
  obtain ⟨f⟩ := hf
  obtain ⟨hs,hm⟩ := h₀ f
  have hTie : ∀ x : State, Trajectory.Body.Safe (2*β) J M x → Tie (f.sample x) P :=
    fun x h => ht _ (f.at_length x) (f.valid h)
  constructor
  · intro L L' x z hx hz hl hl' he
    exact (earlier_distance hu v g f hs hm hA hR hn hn'
      hTie hx hz hl hl' he).trans hp
  intro L L' x z hx hz hl hl' he c hcz y hy g'
  have h₀ := Gauge.ordered_mass hs hA hm hn hn' hx.raised_safe hz.raised_safe he
    (hcz.1.trans hcz.2) (hx.early_reading hu hl v g f hs (hTie _ hx.raised_safe) hR)
    (hz.early_reading hu hl' v g f hs (hTie _ hz.raised_safe) hR)
  exact f.double_through v g' hy (h₀.2 c hcz y)

end Critical.Shield.Method.Vary
