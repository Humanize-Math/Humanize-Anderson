import Critical.JointCellPrior
import PaperAlignment.CommonSiteUniform

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSitePowerPrefixFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Reset LinearFlow LinearFlow.Meter
variable {c₀ : Contact (Space Ω) β}

open WickPrefix
variable {scope : Course (Space Ω) m → Prop}

theorem power_entry (h : PeelControl W φ q m 2 B J rates tail) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop,
      ∀ b : Visit (law P : Measure (Space Ω)) scope,
        b.p.i.length = N → ObservedRecord W φ q m 2 B J rates b.p b.j →
        ∀ j ≤ b.j, ∀ t ∈ b.p.r.arc j,
        PointCut.Entry (supply P) (courseField b.p j t) t N C := by
  let e := truncated tail
  obtain ⟨K,C,hK,hC,hp⟩ := PointCut.prior_entries W φ m 2 B J e (min_le_right _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [hp,upto (scope:=scope) h hK,
    (tendsto_roughThreshold_atTop_zero e.f 4).eventually (ge_mem_nhds e.top)] with N hp hh ht
  intro b ha hv j hj t hl
  have hs : priorSafe b.p P j := fun i hi => hv.2.1 i (hi.trans_le hj)
  exact hp ha hv.1 ht (hj.trans_lt b.inside) hs hl le_rfl ((hh b ha hv j hj t hl).2 t hl le_rfl).2

theorem power_first (h : PeelControl W φ q m 2 B J rates tail)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, ∀ {R : ℝ} {a : Trajectory.Rules},
      Gain W φ m B J R (rates.height φ β J) N a →
      ∀ {M L : ℝ} (v : Gauge W φ m B M) {x : State},
        N ≤ M → M ≤ L → L ≤ 2*N →
        Trajectory.Body.Safe β J M x → Through (v.sample x) P (-β*L) R →
        PointCut.Entry (supply P)
          (courseField (v.sample x) ((v.sample x).r.firstFace (-N/100)) (-N/100))
          (-N/100) M C := by
  obtain ⟨C,hC,hc⟩ := power_entry (scope:=fun _ => True) h
  obtain ⟨X,hX⟩ := eventually_atTop.mp hc
  refine ⟨C,hC,?_⟩
  filter_upwards [Mesh.log_clearance,eventually_ge_atTop (1024:ℝ),eventually_ge_atTop X]
    with N hlog hn hx'
  intro R a hg M L v x hM hL hN hx hs
  have hu := hL.trans hN
  have hi := hg.inward v hM hx
  obtain ⟨b,r,heq,hy,h₀,hr,_⟩ := timed_visit hb hβ hn hM hu hL
    (by linarith only [hN,hM]) le_rfl (by linarith only [hn])
    (hlog hM hu (by linarith only [hn])) hx hi hs
  have hv := time_record hx hi hs heq hy
  have hu' : -N/100 ≤ r.logRadius (r.k+1) := by linarith only [hn,hr]
  obtain ⟨i,ii,hi'⟩ := v.time_face hb hβ hM hu x
  obtain ⟨jj,hj',_⟩ := v.scan_agree (v:=v) le_rfl rfl ii hi'
  obtain ⟨j₁,j₂,_⟩ := observed_on_arc r heq hv jj hj' hu'
  have hm : b.p.i.length = M := by rw [heq,v.at_length]
  have ha := hX M (hx'.trans hM) b hm hv _ (j₁.trans r.prior) _
    (show -N/100 ∈ b.p.r.arc _ by rw [heq]; exact hj')
  rw [heq] at ha
  exact ha

end Gauge
end Critical.Shield.Method.Vary
