import PaperAlignment.VaryEndpointRouteBand
import PaperAlignment.VaryEndpointRouteRead
import PaperAlignment.VaryEndpointRouteVertex

/-! The derivative along the bare mass segment with the true initial matrix. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance varyEndpointRouteSlopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {N K B J : ℝ}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Critical.Shooting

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


variable {x c : ℝ} {rates : Contact.Rates}

theorem top_slope (hh : GateWindow W φ m B J (2*b.B) (scale f.i.last))
    (hi : 1 ≤ f.i.length) (hN : 1 ≤ scale f.i.last) (hj : b.M < J)
    (g : Gauge W φ m.half B f.i.length)
    (hs : ∀ t ∈ points (b.ends f.i), Trajectory.Body.Safe (d.s.β/2) J f.i.length (f.body t))
    (hn : 0 < (⌊f.i.length⌋₊:ℝ)) (hw : Nonempty (Mesh s.setup (scale f.i.last) (micro (2+1) B f.i)))
    (hk : GateLinks W φ m B f.i.length) (hf : ∀ w : Mesh s.setup (scale f.i.last) (micro (2+1) B f.i),
      ∀ c ∈ points (b.ends f.i), GateFace W φ m B (4*(2*b.B)) (firstSample W φ m B f hn w c))
    (hmass : ∀ t ∈ points (b.ends f.i), |t| ≤ 2*Real.exp (2*f.i.length))
    (hdef : |f.i.y*Real.sqrt f.G.det/f.i.length-1| ≤ 1/Real.sqrt f.i.length)
    (hseg : (twoChart v).EndSegments φ W d B s m J (4*(2*b.B)) f.i.last)
    (hcube : matrixCube f.G (1/Real.sqrt f.i.length))
    (hη : 0 < v.η)
    (hlarge : 100 < 2*b.B)
    (hc : c ∈ points (b.ends f.i)) (hx : x ∈ points (b.ends f.i))
    (hsize : rates.height φ (d.s.β/2/2) R ≤ b.B/10)
    (hact' : ActivePoint φ W s.half.half m.half.half B R rates
      (record f.i.length_pos (f.body c)))
    (hact : ActivePoint φ W s.half.half m.half.half B R rates
      (record f.i.length_pos (f.body x))) :
    let v := twoChart v
    MassSlope (v.physicalMean φ W d B s m (v.radialChoice d B s) f.i.last f.i f.G)
      (d.s.β*scale f.i.last) f.i.length ((1:ℝ)/4*scale f.i.last^(-v.η)) c x := by
  intro v'
  obtain ⟨F,hF,hcut,h₁,h₂⟩ := top_signals hh hlarge hi g hs hc hx hsize hact' hact
  have hb := top_between (v:=v) hh hi hN hj g hs hcut hn hw hk hf hmass hdef
    hseg hcube hη hF hc hx h₁ h₂
  have ho : uIoo c x ⊆ uIcc c x := Ioo_subset_Icc_self
  have hs' := top_interval (v:=v) hh hi hj g hs hcut
    (ho.trans (uIcc_subset_Icc hc hx))
    (fun t ht => hb t (ho ht)) (hmass x hx)
  obtain ⟨hl,hu⟩ := f.i.dyadic hi
  exact hseg f.i.last le_rfl (Vary.atMass f.initial x (hmass x hx)) hl hu.le
    c (hmass c hc) ⟨hcube,hdef⟩ hs'

namespace Walk

theorem apex_reading {rates : Contact.Rates} {e : TailRange} {ρ : ℝ} (v : Chart)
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

end Walk

end Critical.Shield.Method.Vary.MatrixStart
