import Critical.TransitGateFirstHeld
import Critical.TransitGateFirstLower
import Critical.TransitGateActualRead

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitGateFirstPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def AtCut (J ρ : ℝ) (i : Cutoff) (x : ℝ) : Prop :=
  let v := p.installed f A z J
  |v.localMean φ W d B s m i.last (v.record i x i.last) -
    v.physicalMean φ W d B s m (v.radialChoice d B s) i.last i 1 x| ≤
      Real.exp (-ρ*scale i.last)/4

theorem first_price (hd : d.s.β ≤ 10*s.δ)
    (hβ : ρ < d.s.β/120) (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hwindows : ∀ᶠ N in atTop, GateWindow W φ m B J b.B N)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hwide : p.FullTop f A z J u) :
    ∀ᶠ i in Cutoff.approach u, ∀ hi hk, ∀ t : Launch W i b, f i = some t →
      ∀ x ∈ points (b.ends i), |t.F x| ≤ b.B →
      ∀ g : Gauge W φ m B (scale i.last), g.Standard →
        Descent.HeldAt W φ m B J b.B (scale i.last) i.length (Trajectory.Body.entry i x)
          (g.mark ((p.run i hi hk).upperState hi hk x)) ρ →
        p.AtCut f A z J ρ i x := by
  let v := p.installed f A z J
  have ht : Tendsto Cutoff.last (Cutoff.approach u) atTop := (v.model φ (Seed.copy W 0)).diverges (u := u)
  filter_upwards [hwide,Seed.sqrt_defect (u := u),
    ht.eventually (p.held_values f A z hs data hwindows b.pos.1 hd hβ),
    ht.eventually (scale_tendsto.eventually (gate_links W φ m B hd))]
    with i htop hdef hprice hlink hi hk t he x hx hu g hstd hheld
  obtain ⟨hl,hh⟩ := i.dyadic hi
  obtain ⟨hsafe,hm,_⟩ := htop t he x hx hu
  have heq := p.top_represents f A z hi hk hsafe hm
  have hm' : g.Agrees (v.radialChoice d B s) := hstd.agrees rfl
  have hmk : g.mark (p.vertexState i x i.last) =
      v.localMean φ W d B s m i.last (v.record i x i.last) := by
    unfold Chart.localMean
    rw [heq]
    exact Gauge.mark_physical v d (v.radialChoice d B s) g rfl
      (by linarith only [s.beta,hlink.small]) hsafe (hm' _)
  rw [p.vertex_top hi hk] at hmk
  have hentry := hheld.1.safe.toInside
  have h₁ := entry_cut i.length_pos hentry
  have h₂ := (values i.length_pos _ hentry).2.2.trans (Trajectory.Body.initial i x)
  have h₃ : (record i.length_pos (Trajectory.Body.entry i x)).c = x :=
    (values i.length_pos _ hentry).1
  have hc : v.ShortClock (record i.length_pos (Trajectory.Body.entry i x)) := by
    constructor
    · rw [h₂]
      intro l k
      rw [sub_self,abs_zero]
      positivity
    rw [h₁,h₂,Matrix.det_one,Real.sqrt_one,mul_one]
    exact hdef
  have hr := hprice hl hh.le hheld hc
  rw [h₁,h₂,h₃,hmk] at hr
  exact hr

end Batch
end Critical.Shield.Method.Vary
