import PaperAlignment.VaryEndpointRouteStamp

/-! The two readings on one physical mesh at neighboring dyadic scales.
The low comparison is obtained before any tightness or zero-mass choice. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyEndpointRouteReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {N K B J : ℝ}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}


variable {α T : ℝ} {ι : Type*} {l : Filter ι} {x : ι → VaryEndpoint.Frame} {u : ℝ}
  {w : PAM4D.Grid 4 → ℂ} {ε : ℝ}


open Trajectory (Chart)
open Trajectory.Chart
variable {v : Chart} {d : LocalPlan (v.rate/2)} {s : Plan d.s.β} {m : Method s.setup}
  {j : ℕ} {z : ℝ}
namespace Walk
variable (p : Walk W m B f b k)

variable {p}
private theorem route_reading {rates : Contact.Rates} {e : TailRange} {ρ : ℝ} (v : Chart)
    (d : LocalPlan (v.rate/2)) {s : Plan d.s.β} {m : Method s.setup}
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (data : Tilt.Data W φ m 2 B J (4*(2*R)) rates e (|m.badRate|+12))
    (hwindows : ∀ᶠ N in atTop, GateWindow W φ m B J R N)
    (hr : 0 < R) (hd : d.s.β ≤ 10*s.δ) (hb : ρ < d.s.β/120) :
    let v : Chart := {v with L := 2, hL := by norm_num}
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


theorem route_low {rates : Contact.Rates} {e : TailRange} {ρ : ℝ}
    (hL : v.L = 2) (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (data : Tilt.Data W φ m 2 B J (4*(2*R)) rates e (|m.badRate|+12))
    (hwindows : ∀ᶠ N in atTop, GateWindow W φ m B J R N)
    (hr : 0 < R) (hd : d.s.β ≤ 10*s.δ) (hb : ρ < d.s.β/120)
    (hρ : ρ = 8*(2*v.massRate)) :
    ∀ᶠ j in atTop, ∀ {f : VaryEndpoint.Frame} {b : MassBox φ} {k : ℕ}
      (p : Walk W m B f b k) (z : ℝ),
      let a := p.routeStamp v d z
      let y := v.point (j+1) (a (j+1))
      v.ShortClock y →
      Descent.HeldAt W φ m B J R (scale j) (scale (j+1)) (p.routeState z (j+1))
        (v.localMean φ W d B s m j (a j)) ρ →
      v.Started φ W d B s m ((3/2)*R) y j ∧ v.LowError φ W d B s m a j := by
  cases v with
  | mk L hL' M plan recs val rate massRate η =>
    dsimp only at hL
    subst L
    let v : Chart := ⟨2,by norm_num,M,plan,recs,val,rate,massRate,η⟩
    filter_upwards [route_reading v d hs data hwindows hr hd hb] with j hj
    intro f b k p z a y hclock h
    change v.ShortClock ((p.routeStamp v d z (j+1)).point (j+1) 2 (by norm_num)) at hclock
    rw [p.routeStamp_point] at hclock
    have hh := hj (scale_mono (Nat.le_succ j)) (by rw [scale_succ,mul_comm]) h hclock
    rw [hρ] at hh
    dsimp only [y,a,LowError,Chart.point]
    rw [p.routeStamp_point]
    exact hh

end Walk
end Critical.Shield.Method.Vary.MatrixStart
