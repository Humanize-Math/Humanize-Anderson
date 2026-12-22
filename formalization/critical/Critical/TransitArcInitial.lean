import Critical.LinearFirstFast
import Critical.TransitArcTogether

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitArcInitialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open LinearFlow.GridLine

variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}

theorem extend_ends {β β' : ℝ} {w y : Record.Box}
    (h : Ends β D j w y) (hβ : β ≤ β') : Ends β' D j w y :=
  ⟨h.left.trans (by linarith only [hβ]),h.right.trans (by linarith only [hβ]),h.first,h.last⟩

def TopMeter (e : Method q.setup) (J u R T κ : ℝ) : Prop :=
  let v := p.installed f A z J
  ∀ D > (0:ℝ), ∀ᶠ i in Cutoff.approach u,
    ∀ t : Launch W i b, f i = some t →
      ∀ g : Gauge W φ e B (scale i.last), ∃ Z : Fast,
        ∀ x ∈ Critical.Shooting.points (b.ends i), |t.F x| ≤ b.B →
          let w := v.record i x i.last
          Ends (d.s.β/2) D i.last w w →
          ∀ a, g.grounded R T w (Gauge.project (scale i.last) (g.readings (scale i.last))) a →
            ‖a-Z‖ ≤ Real.exp (-(4*κ)*scale i.last)

variable {p f A z}

theorem TopMeter.initial (h : p.TopMeter f A z e J u R T κ) (hγ : d.s.β ≤ γ) (hk : 0 < κ)
    (ht : Gauge.FastWindow W φ e B R T)
    (hA : 1 ≤ K) (h₁ : 0 < δ) (hu' : δ < 1)
    (hL : 0 < L) (hξ : 2*ξ+δ < 1/2) (hK : Ample (K/2)) (hP : L ≤ (K/2)/4)
    (hz : ZeroCosts W φ e B R T K δ L ξ) :
    p.InitialSweep f A z J u κ := by
  let v := p.installed f A z J
  intro D hD
  obtain ⟨J',M,M',hw⟩ := ht.exists
  obtain ⟨P₀,hM⟩ := LinearFlow.Meter.control_exists hL
  obtain ⟨A₀,hA₀⟩ := LinearFlow.Meter.Trace.nearby
  have h₈ := LinearFlow.Meter.budget P₀ L (zero_lt_one.trans_le hA) hξ
  have hs₀ : Tendsto (fun j => 1/Real.sqrt (scale j)) atTop (𝓝 0) := by
    simpa only [one_div,Pi.inv_apply,Function.comp_def,Real.sqrt_inv,Real.sqrt_zero] using
      scale_tendsto.inv_tendsto_atTop.sqrt
  have ht := hs₀.eventually (ge_mem_nhds (show 0 < γ/1024 by have := q.beta; positivity))
  have h₉ := fine_large q.beta D (K/2) A₀ h₁ hu'
  have hl : Tendsto Cutoff.last (Cutoff.approach u) atTop := (v.model φ (Seed.copy W 0)).diverges
  filter_upwards [h D hD,hl.eventually ht,hl.eventually (hw D),hl.eventually (hz D hD),
    hl.eventually (scale_tendsto.eventually h₈),hl.eventually (scale_tendsto.eventually h₉),
    hl.eventually (scale_tendsto.eventually (eventually_ge_atTop (32*D))),
    hl.eventually (scale_tendsto.eventually (eventually_ge_atTop (2:ℝ))),
    hl.eventually (LinearFlow.Line.initial hA h₁ hk)]
    with i hm hβ hreg ⟨g,g',hzero,_⟩ hvv hrr hd hn hfirst
  intro t he a ha ha' x hx hx' w y hends
  have e := hends
  have e₀ := extend_ends e (show d.s.β/2 ≤ γ/2 by linarith only [hγ])
  have e' := extend_ends e₀ (show γ/2 ≤ γ by linarith only [q.beta])
  have hu : scale i.last ≤ 2*scale i.last := by linarith only [scale_pos i.last]
  have hg := hreg.1 g
  have hz' := (hzero w y e₀).zero e' hg le_rfl hu hβ hA₀ hrr hK h₁.le hP hM hvv
  have sc : g.SideControl R T w y (Gauge.project (scale i.last) (g.readings (scale i.last)))
      K (scale i.last) δ := ⟨hg.2 e',hz'⟩
  obtain ⟨a₁,a₂,h₃,h₄,hline⟩ := sc.line hg.1 e' hn hA le_rfl hu hd κ
  obtain ⟨Z,hZ⟩ := hm t he g
  exact hfirst hline (hZ a ha ha' ⟨e.left,e.left,e.first,e.first⟩ _ h₃)
    (hZ x hx hx' ⟨e.right,e.right,e.last,e.last⟩ _ h₄)

end Batch
end Critical.Shield.Method.Vary
