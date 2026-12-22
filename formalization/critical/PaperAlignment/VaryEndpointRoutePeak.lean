import PaperAlignment.VaryEndpointRouteTail
import PaperAlignment.VaryEndpointRouteSlope

/-! Clock and local reading at the first interior vertex. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance varyEndpointRoutePeakFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Walk
variable {x : ℕ → VaryEndpoint.Frame}

theorem top_short (v : Chart) (d : LocalPlan (v.rate/2)) {s : Plan d.s.β} {m : Method s.setup}
    (r : Rules) (H : ℝ)
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G)) :
    ∀ᶠ n in atTop, ∀ {k} {p : Walk W m B (x n) b k}
      (h : p.Control J A H r) {z : ℝ}, (p.plan A).Safe z →
      v.ShortClock (v.point (x n).i.last (h.topStamp v d z)) := by
  have ht := scale_tendsto.comp (MatrixStart.last hw)
  filter_upwards [ht.eventually (Seed.sqrt_clock (clockCost r.accumulated r.δ+H)),
    ht.eventually (eventually_ge_atTop (16:ℝ)),
    ht.eventually (eventually_ge_atTop ((8*r.accumulated)^2)),
    (first_time hw).eventually (eventually_ge_atTop (1:ℝ))]
    with n hclock hn hr hfirst
  intro k p h z hz
  let f := x n
  let w := h.topStamp v d z
  have hp := scale_pos f.i.last
  have hm := h.top_cube hz
  have he := h.topStamp_point v d z
  rw [← he] at hm
  refine ⟨fun i l => (hm i l).trans ?_,hclock _ (w.clock_lower f.i.last hn) ?_⟩
  · rw [div_le_div_iff₀ hp (Real.sqrt_pos.mpr hp),one_mul]
    exact (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hr) (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt hp.le)
  obtain ⟨hb,hx⟩ := h.top_balanced hz
  have hh := hb.tuned.trans (mul_le_of_le_one_right (clockCost_pos r.positive r.power).le
    (Real.rpow_le_one_of_one_le_of_nonpos hfirst (neg_nonpos.mpr r.power.le)))
  have ht' := abs_sub_le (deviation (scale f.i.last) (h.topState z)) (atOrigin f) 0
  rw [sub_zero,sub_zero] at ht'
  change |couplingClock ((w.point f.i.last 2 (by norm_num)).i.y *
    Real.sqrt (w.point f.i.last 2 (by norm_num)).G.det) - scale f.i.last| ≤ _
  obtain ⟨_,_,hG⟩ := values (scale_pos f.i.last) _ hx.toInside
  rw [he,hG,clock_eq _ _ hx.toInside]
  exact ht'.trans (add_le_add hh h.clock)

theorem top_exact (v : Chart) (d : LocalPlan (v.rate/2)) {s : Plan d.s.β}
    {m : Method s.setup} (hM : ∀ j, v.M j = d.s.absolute j s.δ)
    (hb : 0 < B) (hd : d.s.β ≤ 10*s.δ)
    (hav : ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) v.L, Available W φ d s m p B)
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G)) :
    ∀ᶠ n in atTop, ∀ {k} {p : Walk W m B (x n) b k}
      (h : p.Control J A H r) {z : ℝ},
      v.ShortClock (v.point (x n).i.last (h.topStamp v d z)) →
      v.ExactAt φ W d B s m (x n).i.last (h.topStamp v d z) := by
  have ht : Tendsto (fun N : ℝ => 1/Real.sqrt N) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).inv_tendsto_atTop.congr
        (fun N => by rw [Real.sqrt_eq_rpow,Pi.inv_apply])
  have hlast := MatrixStart.last hw
  filter_upwards [hlast.eventually (v.marker_bound φ W d B s m hb),hlast.eventually hav,
    hlast.eventually ((ht.comp scale_tendsto).eventually (ge_mem_nhds
      (show 0 < d.s.β/1000 by have := s.beta; positivity)))]
    with n hm ha hn
  let j := (x n).i.last
  change 1/Real.sqrt (scale j) ≤ d.s.β/1000 at hn
  intro k p h z hs
  have hv : RecordValid d s (v.point j (h.topBox z)) :=
    ⟨fun i l => (hs.1 i l).trans (by linarith only [hn,hd,s.beta]),
      hs.2.trans (by linarith only [hn,s.beta])⟩
  have he := v.marker_read φ W d B s m (hm _ (ha _) hv)
  have hp := Real.rpow_pos_of_pos (mul_pos s.beta (scale_pos (x n).i.last)) (1/4:ℝ)
  unfold ExactAt unscaled Control.topStamp
  dsimp only
  rw [hM,he,marker]
  simp only [signedMean,neg_mul,neg_neg,mul_div_cancel_left₀ _ hp.ne']
  rfl

end Walk
end Critical.Shield.Method.Vary.MatrixStart
