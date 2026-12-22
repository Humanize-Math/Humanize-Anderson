import Critical.TransitStable
import Critical.TransitDirectStep

/-! Continuation of the exact measured shifts by the real mass
estimates. Each later comparison is available on the whole interval
of displacements before the next step is taken. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitResolveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem Stable.changes (h : p.Stable f A z u J U) (hb : 0 < B) (hU : 0 < U)
    (hm : ∀ v, p.Mounted v u J A f) (hp : (p.installed f A z J).SinglePath u) :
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
  filter_upwards [hh,p.installed_exact f A z hb hU hm hp,eventually_ge_atTop j₀] with j hj hv hk
  filter_upwards [hj,hv] with i hi he
  intro hready l hl hu hprev a ha
  have h₁ := he 0 (by rw [abs_zero]; exact hU.le)
  rw [mul_zero,add_zero] at h₁
  obtain ⟨hr,hn,hε⟩ := h₀ l (hk.trans hl)
  have h₂ := (hi hready l hl hu hprev a ha).1
  have hrad := h₂.radii (fun n hn hn' => h₁ n (hl.trans hn) (hn'.trans hu))
    (fun n hn hn' => he a ha n (hl.trans hn) (hn'.trans hu)) hr (by norm_num) hn
  have h₃ := (hrad.step φ (Seed.copy W 0) hu (by norm_num) hε).bound
  rw [Chart.V_measured,Chart.V_measured] at h₃
  exact h₃

theorem Stable.direct (h : p.Stable f A z u J U) (hb : 0 < B) (hU : 0 < U)
    (hm : ∀ v, p.Mounted v u J A f) (hp : (p.installed f A z J).SinglePath u)
    (hlate : p.Later f A z u U J) :
    (p.installed f A z J).DirectSteps φ W d B s m u U := by
  let v := p.installed f A z J
  have hchange := h.changes hb hU hm hp
  obtain ⟨C,hC,hh⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,hlate,hchange,Paths.continue_all (by norm_num : (0:ℝ) < 7)
    (show 0 < v.η from z.pos) (show 0 < v.massRate from z.decay) hU.le] with j hj hv hc hs
  filter_upwards [hj,hv,hc] with i hi hclear hshift
  intro hready a ha x _
  refine ⟨p.installed_valid f A z _ _,?_⟩
  intro l hl hk hh _
  have init (a : ℝ) (ha : |a| ≤ U) : |v.measuredShift i a i.last| ≤ U := by
    rwa [Chart.measuredShift,if_neg (lt_irrefl _)]
  have hu := hs i.last (hl.trans hk.le) (v.measuredShift i) init (hshift hready)
  have he (n) (hn : l < n) (hv : n < i.last) := hu n (hl.trans hn.le) hv.le
  exact ⟨(p.installed_next f A z hk).mpr ⟨hclear l hl hk he a ha,hh⟩,hi hready l hl hk he a ha⟩


end Batch
end Critical.Shield.Method.Vary
