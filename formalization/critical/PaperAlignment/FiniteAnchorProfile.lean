import PaperAlignment.ReferencePower
import PaperAlignment.FiniteCapped
import Critical.Clock

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance anchorRangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Reset LinearFlow LinearFlow.Meter Reset.Comparison

theorem anchor_profile (h : PeelControl W φ q m 2 B J rates tail)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (d : Family m) :
    ∃ X : ℝ, ∀ {r : Rules}, X ≤ r.K → ∀ᶠ N in atTop,
      ∀ {R : ℝ}, Gain W φ m B J R (rates.height φ β J) N r →
      ∀ {M : ℝ} (g : Gauge W φ m B M) {x : State},
        N ≤ M → M ≤ 2*N → Trajectory.Body.Safe β J M x → Through (g.sample x) P (-β*M) R →
        ∀ j < (g.sample x).r.k, -N/100 ∈ (g.sample x).r.arc j →
          matrixCube (g.observedMatrix x j (-N/100)) (1/128) ∧
          1/(4*N) ≤ g.observedVar x j (-N/100) ∧ g.observedVar x j (-N/100) ≤ 1/8 := by
  obtain ⟨X,hX⟩ := shift_order h hb hβ d
  refine ⟨X,?_⟩
  intro r hk
  filter_upwards [Mesh.log_clearance,eventually_ge_atTop (65536:ℝ),
    h.profile_uniform (scope:=fun _ => True) hb d,hX,eventually_ge_atTop (256*r.K),
    eventually_ge_atTop (8*(|rates.L| *(2*Real.pi)^2))] with N hlog hn hp hs hk' hbig
  intro R hg M g x hM hN hx ht j jj hj'
  refine ⟨site_tight_cube hn hk' hx hM (hs hk hg g hM le_rfl hN hx ht j jj hj'),?_⟩
  have hi := hg.inward g hM hx
  obtain ⟨v,u,heq,hy,_,hr,_⟩ := timed_visit hb hβ (by linarith only [hn]) hM hN le_rfl
    (by linarith only [hN,hM]) le_rfl (by linarith only [hn])
    (hlog hM hN (by linarith only [hn])) hx hi ht
  have hv := time_record hx hi ht heq hy
  have hu' : -N/100 ≤ u.logRadius (u.k+1) := by linarith only [hn,hr]
  obtain ⟨j₁,j₂,_⟩ := observed_on_arc u heq hv jj hj' hu'
  have hm : v.p.i.length = M := by rw [heq,g.at_length]
  have hx' := hp v (hM.trans_eq hm.symm) hv u j j₁ _ j₂
  rw [hm] at hx'
  rw [variance_on_arc u heq hv j₁ j₂]
  refine ⟨le_trans ?_ hx'.1,hx'.2.trans ?_⟩
  · rw [div_le_div_iff₀ (by linarith only [hn]) g.pos]
    linarith only [hN]
  · rw [div_le_iff₀ g.pos]
    linarith only [hbig,hM]

end Gauge
end Critical.Shield.Method.Vary
