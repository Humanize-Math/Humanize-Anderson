import Critical.TransitLevelControl

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitLevelReadInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {rates : Contact.Rates} {e : TailRange}

theorem lift_readings (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hj : 1 ≤ J) (hJ : Half.threshold φ 2 B ((3/2)*b.B) < J-1)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12)) :
    let v := p.installed f A z J
    ∀ᶠ j in atTop, ∀ n, j ≤ n → n ≤ j+1 →
    ∀ (y : Record.Box) (a : ℝ),
      let w := v.point (j+1) y
      v.ShortClock w → LiftPoint W φ m B b.B j w a →
      ∀ g : Gauge W φ m.half B (scale (j+1)), ∀ J' : ℝ,
      Trajectory.Body.Safe (d.s.β/2) J' (scale (j+1)) (massFibre (j+1) y a) →
      |g.meter (scale (j+1)) (massFibre (j+1) y a) (-d.s.β*scale n) -
        v.physicalMean φ W d B s m (v.radialChoice d B s) n w.i w.G a| ≤
          Real.exp (-(d.s.β*scale (j+1))/60)/16 := by
  intro v
  obtain ⟨D,hD⟩ := hs s
  have hr : 0 < (3/2)*b.B := by linarith only [b.pos.1]
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp
    ((v.short_probes φ W d B s m hs J (4*(2*b.B))).and
      ((scale_tendsto.eventually (eventually_ge_atTop D)).and
      ((scale_tendsto.eventually (gate_links W φ m B data.close)).and
      ((scale_tendsto.eventually data.last).and
        (scale_tendsto.eventually (v.started_room φ W d B s m data le_rfl hj hr hJ))))))
  filter_upwards [eventually_ge_atTop j₀] with j hj₀
  intro n hn hn' y a w hc h g J' hx
  obtain ⟨hprobe,h₁,_⟩ := h₀ n (hj₀.trans hn)
  obtain ⟨_,_,hk,hlast,hroom⟩ := h₀ (j+1) (Nat.le_succ_of_le hj₀)
  have hl := scale_mono hn'
  have hu : scale (j+1) ≤ 2*scale j := by rw [scale_succ,mul_comm]
  have hu' := hu.trans (mul_le_mul_of_nonneg_left (scale_mono hn) (by norm_num))
  have ht := (hD _ h₁ w.i (hl.trans w.size.length.ge)
    (w.size.length.le.trans hu') w.size.strength).1
  let w' : Record.Point (scale (j+1)) 2 := { w with c := a, mass := h.1 }
  obtain ⟨_,hm,hb⟩ := hroom w' j hu hc h.2
  have hy : v.SafeMasses φ W d B s m J (4*(2*b.B)) w n {a} := by
    refine ⟨?_,?_⟩ <;> rintro t rfl
    · exact hm t (by change |t-t| ≤ 1; simp)
    intro hn' r i hi he t hmem
    exact (hb n hn hn' r i hi he t hmem).trans
      (mul_lt_mul_of_pos_right (by linarith only [b.pos.1]) w.i.variance_pos)
  have hpos := ht.good.2.1.1
  let r := v.radialChoice d B s n w.i ht.grid_exists
  have hv := hprobe w hl hu' hc {a} (by rintro t rfl; exact h.1) hy a rfl hpos r
  have ho := data.bounds.origin _ hv
  have hp := (hlast w.size.length hv).1
  rw [v.physical_terminal φ W d B s m n w.i (matrixCube_of_upper w.symm w.cube) hpos
    ht.grid_exists a (w.i.y*Real.sqrt w.G.det/scale (j+1)-1) (Seed.point_mass w.size.length h.1)]
  exact hk.compare_decay g hx (g.fibre_mate (z:=y) hu' h.1 (hn:=hpos) (r:=r))
    ho (final_radius _) hp

end Batch
end Critical.Shield.Method.Vary
