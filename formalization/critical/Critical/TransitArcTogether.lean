import Critical.TransitArcModes

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitArcTogetherInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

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
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

variable {p f A z}

theorem ArcModes.same (h : p.ArcModes f A z J u κ) (hκ : 0 < κ)
    (hb : p.BaseRegistered f A z J u) (ht : p.InitialSweep f A z J u κ) :
    p.SameModes f A z J u κ := by
  let v := p.installed f A z J
  refine h.mono fun R hR => hR.mono ?_
  rintro T ⟨K,δ,L,ξ,hK,hδ,hδ',hL,hξ,ha,h₀,hz,hm⟩
  refine ⟨K,δ,L,ξ,hK,hδ,hδ',hL,hξ,ha,h₀,?_⟩
  intro C hC
  have hD : 0 < max C z.D := hC.trans_le (le_max_left _ _)
  obtain ⟨j₀,h₁⟩ := eventually_atTop.mp (hz.combine (κ := κ) hD)
  filter_upwards [hb,hm _ hD,eventually_ge_atTop j₀,eventually_ge_atTop k] with j h₂ h₃ hj hk
  filter_upwards [h₂,h₃,ht _ hD,Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ))]
    with i hb hm ht hi
  intro _ x l hl hl' hv hx _ w y he
  have hki := (hk.trans hl).trans_lt hl'
  constructor
  · have hb' : p.Present f A i (v.plan i).base l := (hb _ hl hl').2
    obtain ⟨t,he₁,ha⟩ := hb' hl'
    obtain ⟨t',he₂,hx⟩ := hx hl'
    have hte : t' = t := Option.some.inj (he₂.symm.trans he₁)
    subst t'
    have ha' := ha hi hki
    have hx' := hx hi hki
    exact ht t he₁ _ (ha'.domain (mem_singleton _)) (ha'.first _ (mem_singleton _))
      _ (hx'.domain (mem_singleton _)) (hx'.first _ (mem_singleton _)) (he _ hl' le_rfl)
  intro n hn hn'
  have hjn := (Nat.le_succ_of_le hl).trans hn
  refine h₁ n (hj.trans hjn) (he n hn hn'.le) (he (n+1) (Nat.le_succ_of_le hn) hn') ?_ ?_
  · intro h
    exact (hm _ n hjn hn' (hb n hjn hn') h).weaken hK (by linarith only [hκ])
  intro h
  exact (hm _ n hjn hn' (p.displaced_registered f A z hl' hv hx hn) h).weaken hK
    (by linarith only [hκ])

theorem ArcModes.dual (h : p.ArcModes f A z J u κ)
    (hU : 0 < U) (hp : (p.installed f A z J).SinglePath u)
    (hb : p.BandRegistered f A z J u U) :
    p.DualModes f A z J u U κ := by
  let v := p.installed f A z J
  refine h.mono fun R hR => hR.mono ?_
  rintro T ⟨K,δ,L,ξ,hK,hδ,hδ',hL,hξ,ha,h₀,hz,hm⟩
  refine ⟨K,δ,24*κ,L,ξ,hK,hδ,le_rfl,hL,hξ,hδ',ha,h₀,?_⟩
  obtain ⟨D,_,hD,_,he⟩ := hp.propagate hU
  have hc := hp.defect hU (show 0 < 2*(d.s.β/2)/1000 by have := s.beta; positivity)
  have hf : Tendsto Prod.fst (Cutoff.approach u ×ˢ Cutoff.approach u)
      (Cutoff.approach u) := tendsto_fst
  have hs : Tendsto Prod.snd (Cutoff.approach u ×ˢ Cutoff.approach u)
      (Cutoff.approach u) := tendsto_snd
  filter_upwards [he,hc,hb,hm D hD,hz.combine (κ := 24*κ) hD] with j hi hc hb hm hz
  have hg := ((v.model φ (Seed.copy W 0)).diverges (u := u)).eventually
    (eventually_gt_atTop (j+1))
  have hall := hi.and (hc.and (hb.and (hm.and hg)))
  filter_upwards [hf.eventually hall,hs.eventually hall] with t
    ⟨hi,hclock,hb,hm,hx⟩ ⟨hi',hclock',hb',hm',hx'⟩
  intro a a' hx₀ hx₁ w y
  change j+1 < t.1.last at hx
  change j+1 < t.2.last at hx'
  have hy : j < t.1.last := lt_trans (Nat.lt_succ_self _) hx
  have hy' : j < t.2.last := lt_trans (Nat.lt_succ_self _) hx'
  refine hz ?_ ?_ (hm _ j le_rfl hy (hb a hx₀)) (hm' _ j le_rfl hy' (hb' a' hx₁))
  · exact ends hD.le ((hi a hx₀).matrix_bound hD le_rfl hy)
      ((hi' a' hx₁).matrix_bound hD le_rfl hy')
      (hclock a hx₀ j (Finset.mem_Ico.mpr ⟨le_rfl,hy⟩))
      (hclock' a' hx₁ j (Finset.mem_Ico.mpr ⟨le_rfl,hy'⟩))
  exact ends hD.le ((hi a hx₀).matrix_bound hD (Nat.le_succ _) hx)
    ((hi' a' hx₁).matrix_bound hD (Nat.le_succ _) hx')
    (hclock a hx₀ (j+1) (Finset.mem_Ico.mpr ⟨Nat.le_succ _,hx⟩))
    (hclock' a' hx₁ (j+1) (Finset.mem_Ico.mpr ⟨Nat.le_succ _,hx'⟩))

end Batch
end Critical.Shield.Method.Vary
