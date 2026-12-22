import Critical.TransitArcPaired

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitArcProductInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {p f A z} {C ρ : ℝ}

theorem PairedStrips.product (h : p.PairedStrips f A z J u K δ κ)
    (hU : 0 < U) (hp : (p.installed f A z J).SinglePath u)
    (hb : p.BandRegistered f A z J u U) :
    let v := p.installed f A z J
    ∀ᶠ j in atTop, ∀ᶠ t in (Cutoff.approach u ×ˢ Cutoff.approach u),
      ∀ a a' : ℝ, |a| ≤ U → |a'| ≤ U →
        let w := v.record t.1 ((v.plan t.1).base + t.1.width*a)
        let y := v.record t.2 ((v.plan t.2).base + t.2.width*a')
        Compared K δ κ j w y := by
  let v := p.installed f A z J
  obtain ⟨D,_,hD,_,he⟩ := hp.propagate hU
  have hc := hp.defect hU (show 0 < 2*(d.s.β/2)/1000 by have := s.beta; positivity)
  have hf : Tendsto Prod.fst (Cutoff.approach u ×ˢ Cutoff.approach u)
      (Cutoff.approach u) := tendsto_fst
  have hs : Tendsto Prod.snd (Cutoff.approach u ×ˢ Cutoff.approach u)
      (Cutoff.approach u) := tendsto_snd
  filter_upwards [he,hc,hb,h _ hD] with j hi hc hb ⟨S,hS,hcomp⟩
  have hg := ((v.model φ (Seed.copy W 0)).diverges (u := u)).eventually
    (eventually_gt_atTop (j+1))
  have hm : ∀ᶠ i in Cutoff.approach u, i ∈ S := hS
  have hall := hi.and (hc.and (hb.and (hm.and hg)))
  filter_upwards [hf.eventually hall,hs.eventually hall] with t
    ⟨hi,hclock,hb,hm,hx⟩ ⟨hi',hclock',hb',hm',hx'⟩
  intro a a' hx₀ hx₁ w y
  change j+1 < t.1.last at hx
  change j+1 < t.2.last at hx'
  have hy : j < t.1.last := lt_trans (Nat.lt_succ_self _) hx
  have hy' : j < t.2.last := lt_trans (Nat.lt_succ_self _) hx'
  refine hcomp _ hm _ hm' _ _ j le_rfl hy hy' (hb a hx₀) (hb' a' hx₁) ?_ ?_
  · exact ends hD.le ((hi a hx₀).matrix_bound hD le_rfl hy)
      ((hi' a' hx₁).matrix_bound hD le_rfl hy')
      (hclock a hx₀ j (Finset.mem_Ico.mpr ⟨le_rfl,hy⟩))
      (hclock' a' hx₁ j (Finset.mem_Ico.mpr ⟨le_rfl,hy'⟩))
  exact ends hD.le ((hi a hx₀).matrix_bound hD (Nat.le_succ _) hx)
    ((hi' a' hx₁).matrix_bound hD (Nat.le_succ _) hx')
    (hclock a hx₀ (j+1) (Finset.mem_Ico.mpr ⟨Nat.le_succ _,hx⟩))
    (hclock' a' hx₁ (j+1) (Finset.mem_Ico.mpr ⟨Nat.le_succ _,hx'⟩))


theorem coupled_intervals {a₀ : ℕ → Record.Box → Record.Box → ℝ}
    (hκ : 0 < κ) (hc : ∀ᶠ j in atTop, p.Coupled f A z J u U κ C ρ a₀ j) :
    let v := p.installed f A z J
    ∀ᶠ j in atTop, ∀ᶠ t in (Cutoff.approach u ×ˢ Cutoff.approach u),
      ∀ a a' : ℝ, |a| ≤ U → |a'| ≤ U →
        let w := v.record t.1 ((v.plan t.1).base + t.1.width*a)
        let y := v.record t.2 ((v.plan t.2).base + t.2.width*a')
        v.IntervalPair φ W d B s m J (4*(2*b.B)) a₀ w y j (24*κ) C ρ := by
  obtain ⟨k₀,h₀⟩ := eventually_atTop.mp hc
  filter_upwards [hc,eventually_gt_atTop k₀,close_scales hκ le_rfl] with j hi hk hclose
  cases j with
  | zero => omega
  | succ n =>
    filter_upwards [hi,h₀ n (Nat.le_of_lt_succ hk)] with t h₂ h₃
    intro a a' ha ha' w y
    constructor
    · intro he
      obtain ⟨hl,hu,_⟩ := h₂ a a' ha ha'
        (hclose (Nat.le_succ (n+1)) le_rfl he)
      exact ⟨hl,hu (n+1) le_rfl (Nat.le_succ _)⟩
    intro he
    obtain ⟨_,hu,hr⟩ := h₃ a a' ha ha'
      (hclose le_rfl (Nat.le_succ (n+1)) he)
    have ht := hu (n+1) (Nat.le_succ _) le_rfl
    exact ⟨ht.1,hr ht.1,ht⟩

end Batch
end Critical.Shield.Method.Vary
