import Critical.MeterManySteps

/-! A scale-free factor for the mask variation after one insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularFeedbackFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open Tangent
open VaryMatrix
open scoped ContinuousMap


open Real

private def limitNoise (x : ℝ) := max (min x (1/8)) (-1/8)

private theorem noise_eq (x : ℝ) : j₀ (limitNoise x) = j₀ x := by
  by_cases hu : 1/8 ≤ x
  · have off (y : ℝ) (hy : 1/8 ≤ y) : j₀ y = 0 := by
      rw [j₀,smoothTransition.zero_of_nonpos (by linarith only [hy] : 2-16*y ≤ 0)]
      ring
    rw [off x hu,off]
    exact le_max_of_le_left (le_min hu le_rfl)
  by_cases hl : x ≤ -1/8
  · have off (y : ℝ) (hy : y ≤ -1/8) : j₀ y = 0 := by
      rw [j₀,smoothTransition.zero_of_nonpos (by linarith only [hy] : 2+16*y ≤ 0)]
      ring
    rw [off x hl,off]
    exact max_le ((min_le_left _ _).trans hl) le_rfl
  rw [limitNoise,min_eq_left (le_of_not_ge hu),max_eq_left (le_of_not_ge hl)]

theorem jitter_control : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, |j₀ x - j₀ y| ≤ K*|x-y| := by
  have hf : ContDiff ℝ 1 j₀ := j₀_smooth.of_le (by simp)
  have hc : ∀ x, limitNoise x ∈ Icc (-1/8) (1/8) := fun x =>
    ⟨le_max_right _ _,max_le (min_le_right _ _) (by norm_num)⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1/8:ℝ)) (b := 1/8)).exists_bound_of_continuousOn
    (hf.continuous_deriv le_rfl).continuousOn
  have hp : 0 ≤ max 0 C := le_max_left _ _
  refine ⟨max 0 C,hp,fun x y => ?_⟩
  have hh := (convex_Icc (-1/8:ℝ) (1/8)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hf.differentiable le_rfl z)
    (fun z hz => (hC z hz).trans (le_max_right 0 C)) (hc y) (hc x)
  rw [noise_eq,noise_eq,Real.norm_eq_abs,Real.norm_eq_abs] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ hp)
  exact (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans
    (max_le le_rfl (by rw [sub_self,abs_zero]; exact abs_nonneg _)))

def jitterRate := 2*switch_exists.choose*jitter_control.choose

theorem jitter_nonneg : 0 ≤ jitterRate :=
  mul_nonneg (mul_nonneg (by norm_num) switch_exists.choose_spec.1.le)
    jitter_control.choose_spec.1

variable (h : s.Room w) (hj : j < s.grid.k) (z z' : ℕ → Ω)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ

def Room.atPoint (h : s.Room w) (j : ℕ) (z : ℕ → Ω) : Sample Unit where
  ref := (h.stage j).ref
  V _ := (h.stage j).V (restore W z)
  meas _ := measurable_const
  symm _ := (h.stage j).symm (restore W z)

local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

include hj in
theorem tape_gate {η : ℝ} (hv : ‖s.potentialAt j w z - s.potentialAt j w z'‖ ≤ η) :
    Above (decisionMatrix) (h.layer j z) (decisionMatrix) (h.layer j z') τ (17*η*(τ/δ₀)) := by
  have ht := s.grid.pos (j+1)
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) q.setup.pos
  have he := (norm_nonneg _).trans hv
  rw [h.potential,h.potential] at hv
  have hc := compare_selected (b:=h.atPoint j z) (c:=h.atPoint j z') (z:=())
    ht hd q.setup.small h.cube h.cube (h.kinetic_stage j) (h.kinetic_stage j)
    (h.gap hj z') (le_refl 0) (by intros; simp) rfl hv (h.bounded hj.le _)
    (by rwa [zero_mul]) (by positivity)
  rw [show matrixHeat h.data.G h.cube = h.symbol from rfl, h.decision_pick] at hc
  exact hc

include hj in
theorem tape_mask {η ρ : ℝ} (hv : ‖s.potentialAt j w z - s.potentialAt j w z'‖ ≤ η)
    (hy : ∀ x, |m.input W s.grid ⌊A⌋₊ j (restore W z) x -
      m.input W s.grid ⌊A⌋₊ j (restore W z') x| ≤ ρ) (x : UnitTorus) :
    |h.mask j z x - h.mask j z' x| ≤ gateRate m switch_exists.choose*τ*η + jitterRate*ρ := by
  let L := switch_exists.choose
  have hl : 0 ≤ L := switch_exists.choose_spec.1.le
  have hs : Switch L := switch_exists.choose_spec.2
  have ht := s.grid.pos (j+1)
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) q.setup.pos
  have he := (norm_nonneg _).trans hv
  have h₁ := tape_gate h hj z z' hv
  have h₂ := tape_gate h hj z' z (by rwa [norm_sub_rev] : ‖s.potentialAt j w z' -
    s.potentialAt j w z‖ ≤ η)
  have ht₁ : ∀ x, |h.output j z x - h.output j z' x| ≤
      (L/m.H+L/δ₀)*((17*η*(τ/δ₀))*(2*m.H+1+6*δ₀)) := by
    rw [h.output_eq hj z, h.output_eq hj z']
    exact decision_change (d := h.atPoint j z) (e := h.atPoint j z') (z := ())
      ht hd (by positivity : 0 ≤ 17*η*(τ/δ₀)) (h.decision_gap hj z) (h.decision_gap hj z')
      h₁ h₂ (m.probes _) m.pos hl hs (m.width.B*Real.sqrt τ) (m.C*(⌊A⌋₊:ℝ)*Real.sqrt τ)
  let ξ := m.input W s.grid ⌊A⌋₊ j
  let b := (h.node j).smooth m.d (Real.sqrt_pos.mpr ht)
  let u := restore W z
  let v := restore W z'
  have hu := (h.node j).delta m.d (Real.sqrt_pos.mpr ht) u v x (fun y _ => ht₁ y)
  have hw := (jitter_control.choose_spec.2 (ξ u x) (ξ v x)).trans
    (mul_le_mul_of_nonneg_left (hy x) jitter_control.choose_spec.1)
  change |ψ (b u x + j₀ (ξ u x)) - ψ (b v x + j₀ (ξ v x))| ≤ _
  rw [ψ,ψ]
  refine (hs _ _).trans ?_
  rw [sub_sub_sub_cancel_right,← mul_sub,add_sub_add_comm,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add hu hw)) (by norm_num : (0:ℝ) ≤ 2)) hl).trans_eq ?_
  unfold gateRate jitterRate
  dsimp only [L]
  ring

end Gauge
end Critical.Shield.Method.Vary
