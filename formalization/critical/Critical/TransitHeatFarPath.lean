import Critical.TransitHeatFarPoints
import Critical.TransitHeatTilePath
import Critical.TransitCloudPadded

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatFarPathInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}

open Shot Alarm.OffBall Shot.Backheat

/-- All terminal tests on the rolling mesh reduce to earlier smooth
rectangular tests at a finite list of full grid steps. -/
theorem late_pairs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hc : Clipping W φ (scatterPrice m+10) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    {b : ℝ} (hb : 0 < b) (hw : heatWidth W φ m B hb K ≤ m.C)
    (hl : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∀ f : ℕ, 2 ≤ f → ∀ᶠ A in atTop,
    ∀ (s : Gauge W φ m B A) {w : Input} {y : ℝ} (p : s.Shot y)
      (h : s.Room w),
      w ∈ Plate β J A → -A/100 ≤ y → y ≤ -β*A/2 → s.BeforeShot w y R →
      (∀ᶠ u in 𝓝 w, s.Room u) →
      h.LateCells (s.grid.firstFace y) (Real.exp ((12/5)*y)) → p.StripRead h f n := by
  obtain ⟨C,_,h₁⟩ := (prepare_window W φ q B hb K (Room.heatReserve_pos m).le).choose_spec
    (m := m) hw hl d
  obtain ⟨C',_,h₃⟩ := arc_ready W φ m B (Room.heatReserve_pos m).le
  obtain ⟨Y,hY,hp'⟩ := pulse_weight (by norm_num : (0:ℝ) ≤ 1)
  have hH : 0 ≤ scatterPrice m := by linarith only [scatterPrice_large m]
  filter_upwards [late_survey W φ m hB d hH hc hT hh hδ hu hg,
    late_activation_sharp W φ m hB d hT hh hδ hu hg] with R hr hr₁
  filter_upwards [hr,hr₁] with J hJ hr₂
  obtain ⟨n,hn,h₂⟩ := hJ
  refine ⟨n,hn,?_⟩
  intro f hf
  let e := f+2+2*(4*n)
  filter_upwards [h₁ e (n+1),h₂ e,h₃ (e+1) (2*n+3),account W φ m B,
    eventually_ge_atTop (8*(2+1+B+1)+2),rare_fields W φ,
    Room.near_price (W := W) (φ := φ) (B := B) m (2*n+1) e ((e+1+2)*(6*n+15)),
    Room.far_price (W := W) (φ := φ) (B := B) m (2*n+1) e,Room.sharp_window q e,
    Room.stripe_loss (2*n+1) ((e+1+2)*(6*n+15)) q.beta,hr₂,
    eventually_ge_atTop (128:ℝ),
    late_tile (W := W) (φ := φ) (B := B) (m := m) e,
    Room.polynomial_margin (Y^2) 0 (by norm_num : (2:ℝ) < 70)]
    with A ha ha' hq hacc hA hrare hr' hr₀ hb' hz hact' hA' hind hY' s w y p h hP hx hy hs hW hlate
  have hact := hact' s p h hP hs hW hlate
  obtain ⟨ε,D,κ,l,hε,hp⟩ := ha s
  have hc' := ha' s p h hP hx hs hW
  obtain ⟨ε',harc⟩ := hq s
  obtain ⟨j,hj,hj',ht⟩ := hind p hx
  have hh : 1+2*Real.exp (A/64) ≤ Real.exp (A/32) := by
    have hh : 3 ≤ Real.exp (A/64) := by linarith only [hA',Real.add_one_le_exp (A/64)]
    rw [show A/32 = A/64+A/64 by ring,Real.exp_add]
    nlinarith only [hh]
  have hi := p.inside hj
  rw [pow_zero,mul_one] at hY'
  have hfew := h.few p.bound hact (Real.exp_pos _).le e
    (hb' ((Nat.cast_le.mpr p.bound).trans s.grid.count) hy)
  have hm := h.measurable_scatter (s.grid.firstFace y) n e
  rw [hj] at hfew hm hc'
  have h0 := mul_pos q.beta s.pos
  exact p.strip_points h hj hj' (hacc s) hW hx (by linarith only [hy,h0]) hrare hY hp' hY' hh hm hc'
    (h.local_panel hi hj' (hacc s) hA hW hb hε hp harc (Real.exp_pos _).le hfew
      (hr' hi) (hr₀ hi) (Nat.le_succ _) hf ht) (hz hy)

end Gauge
end Critical.Shield.Method.Vary
