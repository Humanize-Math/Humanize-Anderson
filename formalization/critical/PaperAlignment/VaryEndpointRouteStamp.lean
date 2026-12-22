import PaperAlignment.VaryEndpointRouteGate
import Critical.TransitClock

/-! The signed mean of the same record occupies its reading coordinate.
The endpoint and the weak law are unchanged by storing this number. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyEndpointRouteStampFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def routeStamp (v : Chart) (d : LocalPlan (v.rate/2)) {s : Plan d.s.β} {m : Method s.setup}
    (p : Walk W m B f b k) (z : ℝ) (j : ℕ) : Record.Box :=
  let w := p.routeBox z j
  w.writeValue (d.s.absolute j s.δ) (v.marker φ W d B s m j w)

theorem routeStamp_point (z : ℝ) (j : ℕ) :
    (p.routeStamp v d z j).point j 2 (by norm_num) = p.routePoint z j :=
  p.routeBox_point z j

theorem routeStamp_law (hl : j < f.i.last) (z : ℝ) :
    coarse φ W j (p.routeStamp v d z j) = lawHomeo.symm (p.vertex z j) := by
  rw [coarse,p.routeStamp_point,p.routePoint_law hl]

theorem routeStamp_mark (hL : v.L = 2)
    (hx : Trajectory.Body.Safe d.s.β J (scale j) (p.routeState z j))
    (hn : 1/Real.sqrt (scale j) ≤ d.s.β/256)
    (w : Gauge W φ m B (scale j)) :
    w.canonical.mark (p.routeState z j) =
      v.localMean φ W d B s m j (p.routeStamp v d z j) := by
  have he : w.canonical.Agrees (v.radialChoice d B s) := w.standard_canonical.agrees hL
  have hm := Gauge.mark_physical v d (v.radialChoice d B s) w.canonical hL hn hx (he _)
  unfold Chart.localMean Chart.point
  cases v with
  | mk L hL' M plan recs val rate massRate η =>
    dsimp only at hL
    subst L
    rw [p.routeStamp_point]
    exact hm

variable {p}
theorem route_short (v : Chart) (r : Rules) (H : ℝ) :
    ∀ᶠ j in atTop, ∀ {w : Record.Box} {ξ : ℝ}, |ξ| ≤ H →
      Tuned r ξ (scale j) (w.point j 2 (by norm_num)) → v.ShortClock (v.point j w) := by
  filter_upwards [scale_tendsto.eventually (Seed.sqrt_clock (clockCost r.accumulated r.δ+H)),
    scale_tendsto.eventually (eventually_ge_atTop (16:ℝ)),
    scale_tendsto.eventually (eventually_ge_atTop ((4*r.accumulated)^2))]
    with j hclock hn hr
  intro w ξ hξ ht
  have hp := scale_pos j
  refine ⟨fun i l => (ht.1 i l).trans ?_,hclock _ (w.clock_lower j hn) ?_⟩
  · rw [div_le_div_iff₀ hp (Real.sqrt_pos.mpr hp),one_mul]
    exact (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hr) (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt hp.le)
  · have hh := ht.2.trans (mul_le_of_le_one_right (clockCost_pos r.positive r.power).le
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hn] : 1 ≤ scale j)
        (neg_nonpos.mpr r.power.le)))
    have hh' := abs_sub_le (couplingClock (w.clock j) - scale j) ξ 0
    rw [sub_zero,sub_zero] at hh'
    exact hh'.trans (add_le_add hh hξ)

theorem route_exact (v : Chart) (d : LocalPlan (v.rate/2)) {s : Plan d.s.β}
    {m : Method s.setup} (hM : ∀ j, v.M j = d.s.absolute j s.δ)
    (hb : 0 < B) (hd : d.s.β ≤ 10*s.δ)
    (hav : ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) v.L, Available W φ d s m p B) :
    ∀ᶠ j in atTop, ∀ {f : VaryEndpoint.Frame} {b : MassBox φ} {k : ℕ}
      (p : Walk W m B f b k) (z : ℝ),
      v.ShortClock (v.point j (p.routeStamp v d z j)) →
      v.ExactAt φ W d B s m j (p.routeStamp v d z j) := by
  have ht : Tendsto (fun N : ℝ => 1/Real.sqrt N) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).inv_tendsto_atTop.congr
        (fun N => by rw [Real.sqrt_eq_rpow,Pi.inv_apply])
  filter_upwards [v.marker_bound φ W d B s m hb,hav,
    (ht.comp scale_tendsto).eventually (ge_mem_nhds
      (show 0 < d.s.β/1000 by have := s.beta; positivity))]
    with j hm ha hn
  change 1/Real.sqrt (scale j) ≤ d.s.β/1000 at hn
  intro f b k p z hs
  have hv : RecordValid d s (v.point j (p.routeBox z j)) :=
    ⟨fun i l => (hs.1 i l).trans (by linarith only [hn,hd,s.beta]),
      hs.2.trans (by linarith only [hn,s.beta])⟩
  have he := v.marker_read φ W d B s m (hm _ (ha _) hv)
  have hp := Real.rpow_pos_of_pos (mul_pos s.beta (scale_pos j)) (1/4:ℝ)
  unfold ExactAt unscaled routeStamp
  dsimp only
  rw [hM,he,marker]
  simp only [signedMean,neg_mul,neg_neg,mul_div_cancel_left₀ _ hp.ne']
  rfl

end Walk
end Critical.Shield.Method.Vary.MatrixStart
