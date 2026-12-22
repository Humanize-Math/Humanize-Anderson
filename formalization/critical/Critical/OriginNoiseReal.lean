import Critical.OriginNoiseMeter
import Critical.OriginNoisePrice

/-! Initial kinetic readings in the variance direction. In this direction
the second divided difference carries the reciprocal of the coupling. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originNoiseRealInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open TwoLoop TwoLoop.Return TwoLoop.Return.Difference
local notation "I" => Grid 4

theorem inverse_strength (hp : w ∈ Plate β J A) (p : Fit N A θ)
    (hg : 0 < w.2.1.2.1) :
    1 ≤ (2*w.2.1.2.1)*root N^50 := by
  have hn := zero_lt_one.trans p.positive
  obtain ⟨_,hu⟩ := Plate.limits hp (hn.le.trans p.low)
  rw [fifty hn]
  have hr : Real.sqrt (-w.1) ≤ 2*Real.sqrt N := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hn.le]
    linarith only [hu,p.high,p.positive]
  have hl := hp.2.2.strength.1.trans (mul_le_mul_of_nonneg_left hr hg.le)
  linarith only [hl,Real.two_le_pi]

theorem noise_column (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) {b : ℝ} (hb : 0 < b)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} (s : Gauge W φ m B A) {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ),
    w ∈ Plate β J A → w.2.1.2.1^2*N ≤ 64 →
    hw.self_of_nhds.Activation (s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0)))
      (Real.exp (-b*A)) →
    ∀ e : Bounds, ‖(s.measurements p hu hw e).z 0 (0,0,w.2.1.2.1,0)‖ ≤ 1/50 := by
  filter_upwards [Room.noise_small W φ m B J hb,
    Shot.small_radii φ] with N hL hS
  intro A θ s w hw p hp hq ha e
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
  have hd := hL h hp p hq j hj ((s.grid.onArc hj.le r.arc).before.trans_eq ht) ha
  have hg : 0 < w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1 ▸ h.data.g_positive
  let T := s.measurements p hu hw e
  have hc : ‖T.z 0 (0,0,2*w.2.1.2.1^2,0)‖ * root N ^ 50 ≤ 1 / 50 := by
    unfold T
    rw [s.measure_matrix p hu hw e (Nat.zero_le _)]
    refine le_trans (mul_le_mul_of_nonneg_right (project_small ?_)
      (pow_nonneg (Real.rpow_nonneg (zero_lt_one.trans p.positive).le _) _)) hd
    exact fun k hk => r.noise_bound h hw hj (Real.exp_pos _).le ha hi' hg hs hl hm ht k hk
  have hx : (2*w.2.1.2.1) • ((0,0,w.2.1.2.1,0) : Velocity MatrixData) =
      (0,0,2*w.2.1.2.1^2,0) := by
    simp [Prod.smul_mk]
    ring
  rw [← hx,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_comm
    (2*w.2.1.2.1),mul_assoc] at hc
  exact (le_mul_of_one_le_right (norm_nonneg _) (inverse_strength hp p hg)).trans hc

theorem noise_of_prior (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} (s : Gauge W φ m B A) {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ),
    w ∈ Plate β J A → ⌊-w.1⌋₊ = ⌊A⌋₊ →
    priorSafe (s.fixedCourse hw.self_of_nhds.pos w.2.1) P
      (s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0))) →
    ∀ e : Bounds, ‖(s.measurements p hu hw e).z 0 (0,0,w.2.1.2.1,0)‖ ≤ 1/50 := by
  let U := 1 + Real.log (8*(2+1+B+1))/2
  filter_upwards [noise_column W φ m B J q.beta hu,
    eventually_ge_atTop (20*U/β)] with N hm hn
  intro A θ s w hw p hp hf hv
  have hA := p.positive.le.trans p.low
  have ht : U ≤ β*A/20 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 20),mul_comm U,mul_comm β]
    exact (div_le_iff₀ q.beta).mp (hn.trans p.low)
  have he := hp.2.2.strength.2.trans (by linarith only [Real.pi_le_four] : 2*Real.pi ≤ 8)
  have hg := (Real.pi_pos.trans_le hp.2.2.strength.1).le
  have hq := pow_le_pow_left₀ hg he 2
  rw [mul_pow,Real.sq_sqrt hw.self_of_nhds.pos.le] at hq
  have hh := (mul_le_mul_of_nonneg_left (p.low.trans hp.1) (sq_nonneg w.2.1.2.1)).trans hq
  exact hm s hw p hp (hh.trans_eq (by norm_num)) (hw.self_of_nhds.earlier_safe hp hA ht hf
    (Shot.initial_index p hu s).le hv)

end Gauge
end Critical.Shield.Method.Vary
