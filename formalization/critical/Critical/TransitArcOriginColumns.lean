import Critical.TransitArcOriginDecay
import Critical.OriginNoiseReal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcOriginColumnsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

local notation "Bloc" => Tangent.Match.Velocity MatrixData

structure OriginColumns (F : Bloc →ₗ[ℝ] MatrixData) (g N : ℝ) : Prop where
  mass : ‖F (0,1,0,0)‖ ≤ 1/50 / root N^4
  noise : ‖F (0,0,g,0)‖ ≤ 1/50
  matrix : ∀ u, ‖F (0,0,0,u) - u‖ ≤ (1/50 / root N^4)*‖u‖

theorem origin_columns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) {b : ℝ} (hb : 0 < b)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} (s : Gauge W φ m B A) {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ),
    w ∈ Plate β J A → w.2.1.2.1^2*N ≤ 64 →
    hw.self_of_nhds.Activation (s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0)))
      (Real.exp (-b*A)) →
    (ν₀).real (hw.self_of_nhds.safe (s.grid.firstFace
      (Real.log (Tangent.Radii.radius N A θ 0))))ᶜ ≤ 1/100 / root N^4 →
    let t := Tangent.Radii.radius N A θ 0
    OriginColumns ((s.scheduled p hu (Nat.zero_le _)).kineticRow hw.self_of_nhds hw t)
      w.2.1.2.1 N := by
  filter_upwards [Room.initial_decay W φ m B J hb,Shot.small_radii φ,
    noise_column W φ m B J hb hu] with N hL hS hnoise
  intro A θ s w hw p hp hq ha hv
  let h := hw.self_of_nhds
  let σ := Tangent.Radii.radius N A θ 0
  let t₀ := Real.log σ
  let j := s.grid.firstFace t₀
  let r : s.Shot t₀ := s.scheduled p hu (Nat.zero_le _)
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
  have hx : 0 < root N ^ 4 :=
    pow_pos (zero_lt_one.trans_le (Real.one_le_rpow p.positive.le
      (by norm_num : (0:ℝ) ≤ 1/100))) 4
  obtain ⟨hd',hd⟩ := hL h hp p hq j hj ((s.grid.onArc hj.le r.arc).before.trans_eq ht) ha
  refine ⟨?_,?_,?_⟩
  · change ‖Match.project (r.spectrum h hw σ (0,1,0,0))‖ ≤ _
    refine project_small fun k hk => ?_
    have h₀ := r.scalar_bound h hw σ hj (Real.exp_pos _).le ha hi' k hk
      (h.totalBill_int σ j) (h.totalBill_nn σ j)
      (r.bill_estimate h hw hj hs hl hm ht k hk)
    refine h₀.trans ?_
    dsimp only
    rw [ht]
    exact (le_div_iff₀ hx).mpr hd'
  · have hh := hnoise s hw p hp hq ha ⟨0,0,0⟩
    rw [s.measure_matrix p hu hw _ (Nat.zero_le _)] at hh
    exact hh
  intro u
  let G := r.spectrum h hw σ (0,0,0,u)
  let c := (ν₀).real (h.safe j)
  have hc : ‖Match.project (G-c • bowl (tensor u))‖ ≤ (1/100 / root N^4)*‖u‖ := by
    refine project_small fun k hk => ?_
    have h₀ := r.matrix_bound h hw hj (Real.exp_pos _).le ha hi' hs hl hm ht u k hk
    refine h₀.trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ((le_div_iff₀ hx).mpr hd) (norm_nonneg u))
    ring
  rw [map_sub,map_smul,exact_quadratic] at hc
  have he : |c-1| ≤ 1/100 / root N^4 := by
    have hh : (ν₀).real (h.safe j)ᶜ ≤ 1/100 / root N^4 := hv
    have hn : 0 ≤ (ν₀).real (h.safe j)ᶜ := measureReal_nonneg
    rw [measureReal_compl (h.safe_meas hj.le)] at hn hh
    simp only [Measure.real,measure_univ,ENNReal.toReal_one] at hn hh
    unfold c Measure.real
    rw [abs_sub_comm,abs_of_nonneg hn]
    exact hh
  have hl' : ‖c • u-u‖ ≤ (1/100 / root N^4)*‖u‖ := by
    rw [show c • u-u=(c-1) • u by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right he (norm_nonneg u)
  change ‖Match.project G - u‖ ≤ _
  exact (norm_sub_le_norm_sub_add_norm_sub _ (c • u) _).trans
    ((add_le_add hc hl').trans_eq (by ring))

end Gauge
end Critical.Shield.Method.Vary
