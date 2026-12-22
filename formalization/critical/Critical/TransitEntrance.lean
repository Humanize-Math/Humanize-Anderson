import Critical.TransitFirstPair
import Critical.TransitAdvance

/-! Synchronization at the entrance is uniform on the already
surviving shooting values, before choosing a chart displacement. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEntranceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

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

open MeanPath


variable {u U C : ℝ}

theorem first_adjacent (hi : 1 ≤ i.length) (hj : k ≤ j) (hl : j+1 = i.last)
    (hb : d.s.β ≤ 1) (hw : TwoLoop.RangeOK r.K r.allowance (scale j) r.δ)
    (h : Descent.FirstPair i x ((p.run i hi (by omega)).body 2 x) d.s.β J C r) :
    (p.installed f A z J).Adjacent i x j r.outerCost r.δ r.c := by
  have hk : k < i.last := by omega
  have hl' : j < i.last := by omega
  have he : i.stopLength 2 = scale j := by
    rw [← dyadic_index hl',show i.last-j+1=2 by omega]
  have hv : p.vertexState i x j = (p.run i hi hk).body 2 x := by
    rw [p.vertex_interior hi hk _ hl',show i.last+1-j=2 by omega]
  unfold Descent.FirstPair at h
  dsimp only at h
  rw [he,← hv] at h
  obtain ⟨hx,hy,hb',ha,hc⟩ := h
  obtain ⟨hg,ht⟩ := p.interior_reading f A z hi hj hl' hy
  exact Chart.outer_adjacent r hl hb hi hw hg ht hx hy hb' ha hc

def OuterReads (u J : ℝ) : Prop :=
  ∀ᶠ i in Cutoff.approach u, ∀ hi hk, ∀ t : Launch W i b, f i = some t →
    let g := p.run i hi hk
    ∀ x, Arrived t g.observations A 1 {x} →
      ∀ z : Transit, ∀ l, l+1 = i.last →
        (p.installed f A z J).Adjacent i x l r.outerCost r.δ r.c

variable {A} in
theorem outer_reads (r : Rules) (hr' : r.δ < 1/4) (hb : 2*d.s.β ≤ 1) (u : ℝ)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (b : MassBox φ) (hj : b.M < J) (hm : massPrice φ B b.B < J)
    (hgain : ∀ᶠ N in atTop, Gain W φ m B J b.B A N r)
    (hread : ∀ᶠ N in atTop, SingleReading W φ m B J b.B N r C) :
    ∀ᶠ k in atTop, ∀ p : Batch W φ m B r k,
      ∀ (f : ∀ i, Option (Launch W i b)), MeasuredFamily W φ m u B J A b f →
      p.SignalTests u J A f → p.OuterReads f A u J := by
  obtain ⟨L,ht⟩ := eventually_atTop.mp
    ((prepare r hr' s.beta (by linarith only [hb]) (4+2*|u|)).and
      (hread.and (hgain.and (tube_eventually hg (b.pos.2.1.trans hj) b.pos.1 hm))))
  obtain ⟨n,hn⟩ := eventually_atTop.mp (r.measurements hr')
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop L),
    eventually_ge_atTop n] with k hk hkn
  intro p f hf hl
  filter_upwards [hf,hl,Cutoff.length_tendsto.eventually hg,entry_valid b s.beta hj u,
    Seed.terminal_clock (u := u)] with i ⟨t,he,hm⟩ hp hs hx ht₀
  intro hi hv t' he'
  have he'' := Option.some.inj (he'.symm.trans he)
  subst t'
  have hs' (n) (hn : n < i.last+1-k) := ht _ (hk.trans (i.stop_lower hi hv hn))
  have hh := (hp hi hv t he).paired hi (p.follows i hi hv) hb
    (fun n hn => (hs' n hn).2.2.2)
  intro g x ha z l hli
  have hj : k ≤ l := by omega
  exact p.first_adjacent f A z hi hj hli (by linarith only [hb]) (hn l (hkn.trans hj))
    (hh.first_pair (hm.begins hs hx) hi (p.follows i hi hv) ht₀.2
      (fun n hn => (hs' n hn).1) (fun n hn => (hs' n hn).2.2.1)
      (fun n hn => (hs' n hn).2.1) (by omega) ha)


end Batch
end Critical.Shield.Method.Vary
