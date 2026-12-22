import Critical.OriginPointNoise

/-! Initial mass, noise intensity and matrix variations of the
constant-mode reading. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originPointColumnsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (p : s.Shot y) (h : s.Room w)
local notation "k₀" => s.grid.firstFace y
local notation "c₀" => h.contact p.bound p.arc
open Outer.Modulation
local notation "H" => UnitTorusL2
local notation "ν₁" => Seed.product P
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1

theorem scalar_weight (σ : ℝ) (z : ℕ → Ω) :
    h.weightAt (scalarMove σ) z ≤ 1/σ^2 := by
  refine max_le ?_ ?_
  · change ‖(0:Lifts.MatrixData)‖*s.reserve ≤ _
    rw [norm_zero,zero_mul]
    positivity
  have hh : h.initialJet (scalarMove σ) s.surface z = ((1/σ^2:ℝ):ℂ) • (1:Op) := by
    simp only [Room.initialJet,Room.rawJet,scalarMove,zero_smul,zero_mul,map_zero,smul_zero,
      add_zero,sub_zero,multiplication_one]
  rw [hh]
  refine (norm_smul_le ((1/σ^2:ℝ):ℂ) (1:Op)).trans ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le

theorem low_zero : squareSum (periodicFrequency 1 (0:I)) ≤ 128 := by
  norm_num [squareSum,periodicFrequency,gridPoint]

theorem scalar_point (hw : ∀ᶠ u in 𝓝 w, s.Room u) {σ : ℝ}
    (hj : s.grid.firstFace y < s.grid.k) (hr : 0 ≤ R) (ha : h.Activation (k₀) R)
    (hi : h.data.i.ε * φ.radius < 1 / 2)
    (hs : 0 < σ) (hu : σ ≤ 1) (hπ : 2*Real.pi*σ ≤ 1) (ht : (c₀).S = σ^2) :
    let L := h.liftCost (k₀) R (σ^2)
    |σ^2*p.spectrum h hw σ (0,1,0,0) 0 + (ν₀).real (h.safe (k₀))| ≤
      L*(2+L) + ∫ z, h.totalBill σ (k₀) z ∂ν₀ := by
  intro L
  have hh := (h.response_shifts hj p.arc hr ha hi 0 low_zero).1
  have hm := point_square (c₀) (Real.sqrt_nonneg _) hh (1/σ^2) (by positivity)
  have he := p.point_bound h hw hj hs hu hπ ht _ _ (scalar_forward σ _) hm
    (Y := fun _ => -(1/σ^2)) (integrable_const _) (fun z _ => scalar_weight h σ z)
    (by positivity) (fun z _ => by
      rw [p.scalar_response,neg_mul,neg_mul,Complex.neg_re,Complex.re_ofReal_mul,Complex.sub_re,
        Complex.one_re]
      ring)
  rw [setIntegral_const,smul_eq_mul,ht] at he
  have hd := mul_le_mul_of_nonneg_left he (sq_nonneg σ)
  rw [← abs_of_nonneg (sq_nonneg σ),← abs_mul] at hd
  simp only [abs_of_nonneg (sq_nonneg σ)] at hd
  refine le_trans (le_of_eq ?_) (hd.trans (le_of_eq ?_))
  · congr 1
    field_simp
    ring
  · dsimp only [L]
    field_simp

theorem matrix_point (hw : ∀ᶠ u in 𝓝 w, s.Room u) {σ : ℝ}
    (hj : s.grid.firstFace y < s.grid.k) (hr : 0 ≤ R) (ha : h.Activation (k₀) R)
    (hi : h.data.i.ε * φ.radius < 1 / 2)
    (hs : 0 < σ) (hu : σ ≤ 1) (hπ : 2*Real.pi*σ ≤ 1) (ht : (c₀).S = σ^2)
    (u : MatrixData) :
    let L := h.liftCost (k₀) R (σ^2)
    let D := h.fieldCost (k₀) R (σ^2)
    |σ^2*p.spectrum h hw σ (0,0,0,u) 0| ≤
      (1024*σ^2*L+400000*σ^2*D*L+
        (∫ z, h.totalBill σ (k₀) z ∂ν₀) * (σ^2*s.reserve))*‖u‖ := by
  intro L D
  let v := kineticMove u
  obtain ⟨hl,hd⟩ := h.response_shifts hj p.arc hr ha hi 0 low_zero
  have hm := point_matrix (c₀) v.2.1 h.cube rfl hd hl
  have hz : principalAt v.2.1 0 = 0 := by
    simp [principalAt,bowl,matrixForm,periodicFrequency,gridPoint]
  have he := p.point_bound h hw hj hs hu hπ ht _ _ (matrix_forward σ _ u) hm
    (Y := fun _ => 0) (integrable_const _) (fun z _ => (matrix_weight h u z).le)
    (mul_nonneg (norm_nonneg _) (reserve_nn s)) (fun z _ => by simpa only [hz,v,sub_zero] using p.matrix_test h u 0 z)
  rw [integral_zero,sub_zero,ht] at he
  rw [abs_mul,abs_of_pos (sq_pos_of_pos hs)]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq ?_
  change σ^2 * ((1024*L+400000*D*L)*‖u‖+_) = _
  ring

theorem noise_point (hw : ∀ᶠ u in 𝓝 w, s.Room u) {σ : ℝ}
    (hj : s.grid.firstFace y < s.grid.k) (hr : 0 ≤ R) (ha : h.Activation (k₀) R)
    (hi : h.data.i.ε * φ.radius < 1 / 2) (hg : 0 < w.2.1.2.1)
    (hs : 0 < σ) (hu : σ ≤ 1) (hπ : 2*Real.pi*σ ≤ 1) (ht : (c₀).S = σ^2) :
    let L := h.liftCost (k₀) R (σ^2)
    |σ^2*p.spectrum h hw σ (0,0,2*w.2.1.2.1^2,0) 0| ≤
      σ^2*w.2.1.2.1 + (4*σ^2*(B/h.data.i.ε^2)*L^2+2*σ^2*h.startCost*L+
        (∫ z, h.totalBill σ (k₀) z ∂ν₀) * (σ^2*(B/h.data.i.ε^2))) := by
  intro L
  have hp := (s.start 0).hb
  have hl := (h.response_shifts hj p.arc hr ha hi 0 low_zero).1
  have hm := point_noise (c₀) (Real.sqrt_nonneg _) (by positivity) h.clippedJet_bound
    (fun z => h.clip_commute z (-0)) h.symmetric_clip hl
    (h.clip_shifts 0 hi _ (Real.sqrt_nonneg _))
  have he := p.point_bound h hw hj hs hu hπ ht _ _ (noise_forward σ hg)
    (hm.sub h.clipped_average) (Y := fun _ => 0) (integrable_const _)
    (fun z hz => h.noise_weight z (h.safe_good hz).1) (by positivity) (fun z hz => by
      rw [p.noise_response h 0 z hz,Complex.sub_re,Complex.sub_re]
      ring)
  rw [integral_zero,sub_zero,ht,abs_of_pos hg] at he
  rw [abs_mul,abs_of_pos (sq_pos_of_pos hs)]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq ?_
  dsimp only [L]
  ring

end Shot
end Gauge
end Critical.Shield.Method.Vary
