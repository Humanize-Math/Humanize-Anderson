import Critical.MeterRelative
import Critical.MeterSensorRelative

/-! A scale-free factor for the mask variation after one insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

private def two_tests (a b : Choice (Space Ω)) (z : Space Ω) : Choice Bool where
  F i y := if i = true then a.F z y else b.F z y
  measurable := Measurable.ite (measurable_fst (measurableSet_singleton true))
    ((a.measurable.comp measurable_prodMk_left).comp measurable_snd)
    ((b.measurable.comp measurable_prodMk_left).comp measurable_snd)
  range i y := by
    split
    · exact a.range _ _
    · exact b.range _ _

private theorem adjusted (m : Method q.setup) {t E L : ℝ} (a b : Choice (Space Ω)) (z : Space Ω)
    (η : Space Ω → C(UnitTorus,ℝ)) (ht : 0 < t) (hl : 0 ≤ L) (hs : Switch L)
    (he : ∀ y, |a.F z y - b.F z y| ≤ E) (x : UnitTorus) :
    |a.mask m.d ht η z x - b.mask m.d ht η z x| ≤ 2*L*E := by
  let c := two_tests a b z
  let ξ : Bool → C(UnitTorus,ℝ) := fun _ => η z
  have hh := c.mask_diff m.d ht ξ (u := true) (v := false)
    (x := x) (E := E) hs hl rfl (fun y _ => he y)
  exact hh


def gateRate (m : Method q.setup) (L : ℝ) :=
  let δ := 10*q.setup.δ
  2*L*((L/m.H+L/δ)*(17/δ*(2*m.H+1+6*δ)))

theorem gateRate_nonneg (m : Method q.setup) {L : ℝ} (hl : 0 ≤ L) :
    0 ≤ gateRate m L := by
  have hd := q.setup.pos
  have hh := m.pos
  unfold gateRate
  dsimp only
  positivity

def reserve (s : Gauge W φ m B A) := (q.setup.potential+1)/s.startTime

theorem reserve_pos (s : Gauge W φ m B A) : 0 < s.reserve :=
  div_pos (add_pos_of_nonneg_of_pos q.setup.bound zero_lt_one) s.startTime_pos

variable (h : s.Room w) (g : s.Room u) (hj : j < s.grid.k) (z : ℕ → Ω)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ

local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

include hj in
theorem gate_compare {η : ℝ}
    (hk : dist w u*s.reserve ≤ η)
    (hv : ‖s.potentialAt j w z - s.potentialAt j u z‖ ≤ η) :
    Above (decisionMatrix) (h.layer j z) (decisionMatrix) (g.layer j z) τ (17*η*(τ/δ₀)) := by
  have ht := s.grid.pos (j+1)
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) q.setup.pos
  rw [h.potential,g.potential] at hv
  have hc := compare_selected ht hd q.setup.small h.cube g.cube (h.kinetic_stage j) (g.kinetic_stage j)
    (g.gap hj z) dist_nonneg (h.matrix_dist g) (h.decision_pick.trans g.decision_pick.symm)
    hv (g.bounded hj.le _)
  rw [show matrixHeat h.data.G h.cube = h.symbol from rfl, h.decision_pick,
    show matrixHeat g.data.G g.cube = g.symbol from rfl, g.decision_pick] at hc
  refine hc ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) s.startTime_pos.le) dist_nonneg).trans hk
  have hs : δ₀/τ ≤ s.reserve := by
    exact (div_le_div_of_nonneg_right
      (show δ₀ ≤ q.setup.potential+1 by linarith only [q.setup.small,q.setup.bound]) ht.le).trans
      (div_le_div_of_nonneg_left (add_nonneg q.setup.bound zero_le_one)
        s.startTime_pos (s.grid.first _ hj))
  have hh := (mul_le_mul_of_nonneg_left hs dist_nonneg).trans hk
  rw [← mul_div_assoc,div_le_iff₀ ht] at hh
  rwa [← mul_div_assoc,le_div_iff₀ hd]

include hj in
theorem mask_scaled {η L : ℝ} (hl : 0 ≤ L) (hs : Switch L)
    (hk : dist w u*s.reserve ≤ η)
    (hv : ‖s.potentialAt j w z - s.potentialAt j u z‖ ≤ η) :
    ∀ x, |h.mask j z x - g.mask j z x| ≤ gateRate m L*τ*η := by
  have ht := s.grid.pos (j+1)
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) q.setup.pos
  have he := (norm_nonneg _).trans hv
  have h₁ := gate_compare h g hj z hk hv
  have h₂ := gate_compare g h hj z (show dist u w*s.reserve ≤ η by rwa [dist_comm])
    (by rwa [norm_sub_rev])
  have ht₁ : ∀ x, |h.output j z x - g.output j z x| ≤
      (L/m.H+L/δ₀)*((17*η*(τ/δ₀))*(2*m.H+1+6*δ₀)) := by
    rw [h.output_eq hj z, g.output_eq hj z]
    exact decision_change (d := h.stage j) (e := g.stage j) (z := restore W z)
      ht hd (by positivity : 0 ≤ 17*η*(τ/δ₀)) (h.decision_gap hj z) (g.decision_gap hj z)
      h₁ h₂ (m.probes _) m.pos hl hs (m.width.B*Real.sqrt τ) (m.C*(⌊A⌋₊:ℝ)*Real.sqrt τ)
  intro x
  exact (adjusted m (h.node j) (g.node j) (restore W z) (fun _ => m.input W s.grid ⌊A⌋₊ j (restore W z))
    (Real.sqrt_pos.mpr ht) hl hs ht₁ x).trans_eq (by unfold gateRate; ring)

end Gauge
end Critical.Shield.Method.Vary
