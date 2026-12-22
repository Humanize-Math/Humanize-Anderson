import Critical.TransitVisible

/-! Continuation of the displacement and the individual clock
comparison are simultaneous. The initial bound for every mass
is exact at the physical cutoff. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGuardContinueInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 550000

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


open Trajectory.Chart
variable {p f A z} {u U : ℝ}

theorem Stable.guarded_changes (h : p.Stable f A z u J U) (hb : 0 < B) (hU : 0 < U)
    (hm : ∀ v, p.Mounted v u J A f) (hp : p.Visible f A z u U J) :
    p.Changes f A z u J U := by
  let v := p.installed f A z J
  obtain ⟨_,_,hh⟩ := h
  have ht := ((tendsto_rpow_neg_atTop (show 0 < v.η from z.pos)).comp scale_tendsto).const_mul
    ((7:ℝ)/7)
  rw [mul_zero] at ht
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp
    ((reading_budget s.beta (C:=7) le_rfl (show 0 < v.massRate from z.decay)).and
      ((scale_tendsto.eventually (eventually_ge_atTop (1:ℝ))).and
        (ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)))))
  filter_upwards [hh,p.exact_of_guard f A z hb hm,eventually_ge_atTop j₀,hp] with j hj hv hk hs
  filter_upwards [hj,hv,hs] with i hi he hs'
  intro hready l hl hu hprev a ha
  have hg := (hs' l hl hu hprev).2.1
  have hex (b) (hb : |b| ≤ U) (n) (hn : l ≤ n) (hn' : n ≤ l+1) :=
    he _ n (hl.trans hn) (hn'.trans hu) (hg n hn (hn'.trans hu) b hb)
  have h₁ := hex 0 (by rw [abs_zero]; exact hU.le)
  rw [mul_zero,add_zero] at h₁
  obtain ⟨hr,hn,hε⟩ := h₀ l (hk.trans hl)
  have h₂ := (hi hready l hl hu hprev a ha).1
  have hrad := h₂.radii h₁ (hex a ha) hr (by norm_num) hn
  have h₃ := (hrad.step φ (Seed.copy W 0) hu (by norm_num) hε).bound
  rw [Chart.V_measured,Chart.V_measured] at h₃
  exact h₃


theorem Visible.complete (hv : p.Visible f A z u U J)
    (hchange : p.Changes f A z u J U) (hU : 0 < U)
    (hist : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i)) :
    let v := p.installed f A z J
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ a : ℝ, |a| ≤ U →
      let x := (v.plan i).base + i.width*a
      ∀ l, j ≤ l → l < i.last → v.Adjacent i x l r.outerCost r.δ r.c := by
  intro v
  filter_upwards [hv,hchange,Paths.continue_all (by norm_num : (0:ℝ) < 7)
    (show 0 < v.η from z.pos) (show 0 < v.massRate from z.decay) hU.le] with j hj hc hs
  filter_upwards [hj,hc,hist,b.faces (Seed.copy W 0)] with i hi hshift hhist hf
  intro a ha x l hl hk
  have init (a : ℝ) (ha : |a| ≤ U) : |v.measuredShift i a i.last| ≤ U := by
    rwa [Chart.measuredShift,if_neg (lt_irrefl _)]
  have hu := hs i.last (hl.trans hk.le) (v.measuredShift i) init (hshift (hhist.some.ready hf))
  exact (hi l hl hk (fun n hn hv => hu n (hl.trans hn.le) hv.le)).2.2 a ha


end Batch
end Critical.Shield.Method.Vary
