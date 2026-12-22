import Critical.TransitGatePhysical
import Critical.TransitFaceLast

/-! The mean at a lower observation radius is the selected chart
observable at the recorded upper cutoff, to exponential accuracy. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitGateValuesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {R ρ ζ : ℝ} {e : TailRange}

theorem held_values (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (data : Tilt.Data W φ m 2 B J (4*(2*R)) rates e (|m.badRate|+12))
    (hwindows : ∀ᶠ N in atTop, GateWindow W φ m B J R N)
    (hr : 0 < R) (hd : d.s.β ≤ 10*s.δ) (hb : ρ < d.s.β/120) :
    let v := p.installed f A z J
    ∀ᶠ j in atTop, ∀ {L : ℝ} (hL : scale j ≤ L) (_hl : L ≤ 2*scale j) {x : State} {ζ : ℝ},
      let y := record ((scale_pos j).trans_le hL) x
      Descent.HeldAt W φ m B J R (scale j) L x ζ ρ →
      v.ShortClock y →
        |ζ - v.physicalMean φ W d B s m (v.radialChoice d B s) j y.i y.G y.c| ≤
          Real.exp (-ρ*scale j)/4 := by
  intro v
  obtain ⟨D,hD⟩ := hs s
  obtain ⟨C,hC⟩ := eventually_atTop.mp ((gate_links W φ m B hd).and data.last)
  filter_upwards [v.short_probes φ W d B s m hs J (4*(2*R)),
    scale_tendsto.eventually (eventually_ge_atTop D),
    scale_tendsto.eventually (eventually_ge_atTop C),scale_tendsto.eventually hwindows] with j hprobe h₁ h₂ hwin
  intro L hL hl x ζ y h hclock
  have ht := (hD _ h₁ y.i (hL.trans y.size.length.ge)
    (y.size.length.le.trans hl) y.size.strength).1
  obtain ⟨hk,hlast⟩ := hC L (h₂.trans hL)
  have hn := ht.good.2.1.1
  have hm : |y.c-1| < J*y.g^2/y.i.ε^2 := by
    obtain ⟨hc,he,_⟩ := values ((scale_pos j).trans_le hL) _ h.1.safe.toInside
    dsimp only [y]
    rw [hc,he,record_scale]
    exact h.1.safe.bound
  have hg := hwin.have_gauges _ hL
  let w := hg.some
  have hy : v.SafeMasses φ W d B s m J (4*(2*R)) y j {y.c} := by
    refine ⟨fun t hh => (mem_singleton_iff.mp hh).symm ▸ hm,?_⟩
    rintro t rfl
    exact h.runs w hl hr
  have hf := hprobe y hL hl hclock {y.c} (by rintro t rfl;exact y.mass) hy
  let r := v.radialChoice d B s j y.i ht.grid_exists
  have hv := hf y.c rfl hn r
  have ho := data.bounds.origin _ hv
  have hp := (hlast y.size.length hv).1
  rw [v.physical_terminal φ W d B s m j y.i (matrixCube_of_upper y.symm y.cube) hn
    ht.grid_exists y.c (y.i.y*Real.sqrt y.G.det/L-1) (Seed.point_mass y.size.length y.mass)]
  exact h.price w hl hb (scale_pos j) hL hk ho hp

end Batch
end Critical.Shield.Method.Vary
