import Critical.TransitGatePhysical
import Critical.TransitFaceLast

/-! Simultaneous control of the physical mean and the stopped reading at the shorter scale. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitGateSmallInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

open MeanPath

theorem small_of_heights {β R : ℝ} {q : Plan β} {m : Method q.setup}
    {a : Course (Space Ω) m}
    (hr : 0 < R)
    (h : ∀ i ≤ a.r.k, ∀ t ∈ a.r.arc i, |heightAt a P i t| ≤ R*a.i.variance) :
    Half.Small P R a := by
  have hh (i : ℕ) (hi : i ≤ a.r.k) (t : ℝ) (ht : t ∈ a.r.arc i) :
      |heightAt a P i t| < 4*R*a.i.variance :=
    (h i hi t ht).trans_lt (mul_lt_mul_of_pos_right (by linarith only [hr]) a.i.variance_pos)
  have hs : Stop a P (4*R*a.i.variance) a.r.k (a.r.logPoint a.r.k) :=
    ⟨le_rfl,a.r.arc_left _,fun i hi => hh i hi.le,fun t ht _ => hh _ le_rfl _ ht,
      fun h => (lt_irrefl _ h).elim⟩
  have he : |terminalValue a P| ≤ R := by
    unfold terminalValue
    rw [abs_div,abs_of_pos a.i.variance_pos,div_le_iff₀ a.i.variance_pos]
    exact h _ le_rfl _ (a.r.arc_left _)
  unfold Half.Small
  rw [hs.reading_eq]
  change |Cap.clip R (terminalValue a P)| ≤ R
  rw [Cap.clip,min_eq_right (by linarith only [(abs_le.mp he).2,hr]),
    max_eq_right (by linarith only [(abs_le.mp he).1,hr])]
  exact he

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath




variable {rates : Contact.Rates} {u : ℝ}


variable {R ρ ζ : ℝ} {e : TailRange}

theorem held_start (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (data : Tilt.Data W φ m 2 B J (4*(2*R)) rates e (|m.badRate|+12))
    (hwindows : ∀ᶠ N in atTop, GateWindow W φ m B J R N)
    (hr : 0 < R) (hd : d.s.β ≤ 10*s.δ) (hb : ρ < d.s.β/120) :
    let v := p.installed f A z J
    ∀ᶠ j in atTop, ∀ {L : ℝ} (hL : scale j ≤ L) (_hl : L ≤ 2*scale j) {x : State} {ζ : ℝ},
      let y := record ((scale_pos j).trans_le hL) x
      Descent.HeldAt W φ m B J R (scale j) L x ζ ρ →
      v.ShortClock y →
        v.Started φ W d B s m ((3/2)*R) y j ∧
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
  constructor
  · refine ⟨hn,r,small_of_heights (by linarith only [hr]) ?_⟩
    have hm := Descent.HeldAt.mate (x:=x) (m:=m) w hl (hn:=hn) (r:=r)
    have hlen : 1 ≤ L := by linarith only [w.large]
    have hface : GateFace W φ m B (4*(2*R))
        (physical W φ m (2+1) B (scale j) y.i y.c (y.i.y*Real.sqrt y.G.det/L-1)
          (matrixCube_of_upper y.symm y.cube) hn r) := by
      intro _
      refine ⟨ho,hp,?_⟩
      intro l h₀
      have hh := (hlast y.size.length hv).2 l h₀
      exact hh.trans_eq (congrArg (fun x : ℝ => (x⁻¹)^3) y.size.length.symm)
    exact (h.1.finish hwin hlen hL (by linarith only [hr] : 4*(3/2*R) < 4*(2*R))
      w hm (final_radius _).le hface).1
  rw [v.physical_terminal φ W d B s m j y.i (matrixCube_of_upper y.symm y.cube) hn
    ht.grid_exists y.c (y.i.y*Real.sqrt y.G.det/L-1) (Seed.point_mass y.size.length y.mass)]
  exact h.price w hl hb (scale_pos j) hL hk ho hp

end Batch
end Critical.Shield.Method.Vary
