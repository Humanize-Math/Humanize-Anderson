import PaperAlignment.VaryEndpointRouteInterior

/-! The actual bare masses and the two upper readings have the same normalized difference. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance varyEndpointRoutePriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {x : ℕ → VaryEndpoint.Frame} {c : ℕ → ℝ} {ν : Law}
  {t : Batch.Transit} {rates : Contact.Rates} {e : TailRange}


theorem duo_defect (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G)) :
    ∀ᶠ n in atTop, |(x n).i.y*Real.sqrt (x n).G.det/(x n).i.length-1| ≤
      1/Real.sqrt (x n).i.length := by
  filter_upwards [hw.length.eventually (Seed.sqrt_clock (|u|+1)),
    (VaryEndpoint.Window.deviation hw).abs.eventually (ge_mem_nhds (by linarith : |u| < |u|+1)),
    (VaryEndpoint.Window.clock_ratio hw).eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    hw.length.eventually (eventually_ge_atTop (4:ℝ))] with n hh hd hl hn
  refine hh _ ?_ hd
  rw [le_div_iff₀ (x n).i.length_pos] at hl
  unfold VaryEndpoint.clock at hl
  linarith only [hl,hn]

namespace Walk
variable (o : DuoData φ W u d s m B b J A r t rates e)
include o

theorem duo_price (hL : v.L = 2) (hσ : v.massRate = t.σ)
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G)) :
    ∀ᶠ n in atTop, let f := x n
      ∀ {k} {p : Walk W m B f b k} (h : p.Control J A (|u|+1) r) {z : ℝ},
      (p.plan A).Safe z →
      ActivePoint φ W s.half.half m.half.half B (Outer.threshold φ+1) rates
        (record f.i.length_pos (f.body z)) →
      |v.localMean φ W d B s m f.i.last (h.topStamp v d z) -
        v.physicalMean φ W d B s m (v.radialChoice d B s) f.i.last f.i f.G z| ≤
        Real.exp (-(8*(2*v.massRate))*scale f.i.last) := by
  have hσ' : 0 < v.massRate := hσ.symm ▸ t.decay
  have hp : 0 < 8*(2*v.massRate) := by positivity
  have hρ : 8*(2*v.massRate) < r.c/2 := by
    have := (lt_min_iff.mp o.rate).1
    rw [← hσ] at this
    linarith only [this,hp]
  have hβ : 8*(2*v.massRate) < d.s.β/120 := by rw [hσ]; exact (lt_min_iff.mp o.rate).2
  have ht := scale_tendsto.comp (MatrixStart.last hw)
  have htend : Tendsto (fun N : ℝ => 1/Real.sqrt N) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div,id] using
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).inv_tendsto_atTop.sqrt
  filter_upwards [ht.eventually o.stage,ht.eventually (gate_reserve r s.beta hp hρ hβ),
    ht.eventually o.gauges,(first_time hw).eventually o.sight,
    (first_time hw).eventually (narrow_eventually r s.beta (by linarith only [o.beta]) (|u|+1)),
    (MatrixStart.last hw).eventually (apex_reading v d o.fixed.seeds o.tilt
      (o.stage.mono fun _ h => h.window) b.pos.1 o.step hβ),hw.root_box,duo_defect hw,
    (htend.comp ht).eventually (ge_mem_nhds (div_pos s.beta (by norm_num : (0:ℝ)<256)))]
    with n hg ⟨V,hV⟩ ⟨w⟩ hs hnar hread hcube hdef hsmall
  intro f k p h z hz ha
  obtain ⟨hl,hu⟩ := f.i.dyadic h.length
  have hheld := h.top_held hs.1 hV hz hnar hp hβ hg ha o.scan.2.2 w.canonical
  rw [h.topStamp_mark hL (h.top_balanced hz).2 hsmall] at hheld
  have hi := hheld.1.safe.toInside
  obtain ⟨hc,_,hG⟩ := values f.i.length_pos _ hi
  have hshort : (twoChart v).ShortClock (record f.i.length_pos (f.body z)) := by
    unfold ShortClock
    rw [f.cut hi,hG,f.body_matrix]
    exact ⟨hcube,hdef⟩
  have hy := (hread hl hu.le hheld hshort).2
  rw [f.cut hi,hG,f.body_matrix,hc] at hy
  cases v with
  | mk L hL' M plan recs val rate massRate η =>
    dsimp only at hL
    subst L
    exact hy.trans (div_le_self (Real.exp_pos _).le (by norm_num))

end Walk
end Critical.Shield.Method.Vary.MatrixStart
