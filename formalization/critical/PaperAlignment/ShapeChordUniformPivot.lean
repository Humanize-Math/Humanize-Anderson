import Critical.OriginJetScalar
import PaperAlignment.ShapeChordUniformFirst

/-! An additional small factor from the mass column before its
coefficient is inserted into the matched length direction. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance chordUniformPivotOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



open Shot
local notation "I" => Grid 4

theorem segment_scalar_decay {x L σ y : ℝ} (hx : 16 ≤ x) (hσ : 0 < σ)
    (hl : 0 ≤ L) (hu : L*x^30 ≤ x) (hy : Scale x (-200) y) :
    (1/σ^2)*(4*σ^2*L*(2+L)) + y ≤ x^(-25:ℤ) := by
  have hh : Scale x (-29) L := by
    refine Scale.weak (k:=29) hy.big hl ?_
    apply le_of_mul_le_mul_right _ hy.pos
    rw [mul_assoc,← pow_succ,one_mul]
    exact hu
  have hr := (Scale.fixed hy.big zero_le_two hy.big).add hh (l:=2) (by decide) (by decide)
  have hc := ((hh.mul hr).times 4 (by norm_num) (by linarith only [hx])).add hy
    (l:=-25) (by decide) (by decide)
  refine le_trans (le_of_eq ?_) hc.le
  field_simp
  ring

theorem segment_scalar_small (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (η ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) 
    (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {u₀ : Icc (0:ℝ) 1} {A θ : ℝ} (s : Gauge W (segment η ψ u₀.val u₀.property) m B A) {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ),
    w ∈ Plate β J A → w.2.1.2.1^2*N ≤ 64 →
    hw.self_of_nhds.Activation (s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0)))
      (Real.exp (-β*A)) →
    ∀ e : Bounds, ‖(s.measurements p hu hw e).z 0 (0,1,0,0)‖ ≤ root N^(-25:ℤ) := by
  filter_upwards [Room.all_bill_exp W m B q.beta,Room.all_layer_control (W:=W) q B q.beta,
    Shot.small_radii (segment η ψ 0 ⟨le_rfl,zero_le_one⟩),Shot.short_exp (half_pos q.beta),
    grows.eventually (eventually_ge_atTop (16:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1)),
    grows.eventually (eventually_ge_atTop (Room.physicalFactor q B J (segment η ψ 0 ⟨le_rfl,zero_le_one⟩)))]
    with N hB hL hS h₀ hx hx' hD
  intro u₀ A θ s w hw p hp hq ha e
  let φ := segment η ψ u₀.val u₀.property
  let h := hw.self_of_nhds
  let σ := Tangent.Radii.radius N A θ 0
  let t := Real.log σ
  let j := s.grid.firstFace t
  let r : s.Shot t := s.scheduled p hu (Nat.zero_le _)
  let a := h.contact r.bound r.arc
  have hs : 0 < σ := p.pos (Nat.zero_le _)
  have ht : a.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hs]
  have hj : j < s.grid.k := Shot.initial_index p hu s
  obtain ⟨hl,hm,hi⟩ := hS p
  have hi' : h.data.i.ε*φ.radius < 1/2 := by
    have hl := (Plate.limits hp ((zero_lt_one.trans p.positive).le.trans p.low)).1
    rw [Room.data,record_scale]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hl))
      φ.radius_nonneg).trans_lt hi
  have ht' := (s.grid.onArc hj.le r.arc).before.trans_eq ht
  have hc := hB h p j hj ht' ha
  have hg : 0 < w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1 ▸ h.data.g_positive
  obtain ⟨hl',hu'⟩ := Plate.limits hp s.pos.le
  have hm' := hL h p.low hl' (sq_pos_of_pos hs) j hj.le
  obtain ⟨h₁,h₂⟩ := h.physical_lift (R:=Real.exp (-β*A)) hp p (small p hl' hu' hx hx' hg hq)
    hq (t:=σ^2) rfl hm'
  have hy := (h₀ p.low).shrink (integral_nonneg (μ:=(Seed.product P : Measure (ℕ → Ω)))
    (h.totalBill_nn σ j)) hc
  rw [s.measure_matrix p hu hw e (Nat.zero_le _)]
  refine project_small fun k hk => ?_
  have h₃ := r.scalar_bound h hw σ hj (Real.exp_pos _).le ha hi' k hk
    (h.totalBill_int σ j) (h.totalBill_nn σ j)
    (r.bill_estimate h hw hj hs hl hm ht k hk)
  refine h₃.trans ?_
  dsimp only
  rw [ht]
  exact segment_scalar_decay hx hs h₁ (h₂.trans hD) hy

end Gauge
end Critical.Shield.Method.Vary
