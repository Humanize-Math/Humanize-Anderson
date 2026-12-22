import PaperAlignment.ShapeChordEnergy
import Critical.OriginJetLipschitz

/-! Deterministic two-profile Lipschitz bound for the full iteration.
Both runs use the common activation jitter and the same grid. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 980000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent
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


theorem matrix_move (h : (F.pinned r₀).Room w) (g : (F.pinned r₁).Room u) (i j : Fin 4) :
    |h.data.G i j - g.data.G i j| ≤ dist w.2.1.2.2 u.2.1.2.2 := by
  rw [Room.data,Room.data,(values _ _ h.inside).2.2,(values _ _ g.inside).2.2,
    G,G,Matrix.of_apply,Matrix.of_apply,add_sub_add_left_eq_sub,← Real.norm_eq_abs,dist_eq_norm]
  exact norm_le_pi_norm (w.2.1.2.2-u.2.1.2.2) (index i j)

variable (h : (F.pinned r₀).Room w) (g : (F.pinned r₁).Room u) (hj : j < F.grid.k) (z : ℕ → Ω)
local notation "τ" => F.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ

local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

include hj in
theorem gate_compare {η : ℝ}
    (hk : dist w.2.1.2.2 u.2.1.2.2*(F.pinned r₀).reserve ≤ η)
    (hv : ‖(F.pinned r₀).potentialAt j w z - (F.pinned r₁).potentialAt j u z‖ ≤ η) :
    Above (decisionMatrix) (h.layer j z) (decisionMatrix) (g.layer j z) τ (17*η*(τ/δ₀)) := by
  have ht := F.grid.pos (j+1)
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) q.setup.pos
  rw [h.potential,g.potential] at hv
  have hc := compare_selected ht hd q.setup.small h.cube g.cube (h.kinetic_stage j) (g.kinetic_stage j)
    (g.gap hj z) dist_nonneg (matrix_move h g) (h.decision_pick.trans g.decision_pick.symm)
    hv (g.bounded hj.le _)
  rw [show matrixHeat h.data.G h.cube = h.symbol from rfl, h.decision_pick,
    show matrixHeat g.data.G g.cube = g.symbol from rfl, g.decision_pick] at hc
  refine hc ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (F.pinned r₀).startTime_pos.le) dist_nonneg).trans hk
  have hs : δ₀/τ ≤ (F.pinned r₀).reserve := by
    exact (div_le_div_of_nonneg_right
      (show δ₀ ≤ q.setup.potential+1 by linarith only [q.setup.small,q.setup.bound]) ht.le).trans
      (div_le_div_of_nonneg_left (add_nonneg q.setup.bound zero_le_one)
        (F.pinned r₀).startTime_pos (F.grid.first _ hj))
  have hh := (mul_le_mul_of_nonneg_left hs dist_nonneg).trans hk
  rw [← mul_div_assoc,div_le_iff₀ ht] at hh
  rwa [← mul_div_assoc,le_div_iff₀ hd]

include hj in
theorem mask_scaled {η L : ℝ} (hl : 0 ≤ L) (hs : Switch L)
    (hk : dist w.2.1.2.2 u.2.1.2.2*(F.pinned r₀).reserve ≤ η)
    (hv : ‖(F.pinned r₀).potentialAt j w z - (F.pinned r₁).potentialAt j u z‖ ≤ η) :
    ∀ x, |h.mask j z x - g.mask j z x| ≤ gateRate m L*τ*η := by
  have ht := F.grid.pos (j+1)
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) q.setup.pos
  have he := (norm_nonneg _).trans hv
  have h₁ := gate_compare h g hj z hk hv
  have h₂ := gate_compare g h hj z (show dist u.2.1.2.2 w.2.1.2.2*(F.pinned r₀).reserve ≤ η by rwa [dist_comm])
    (by rwa [norm_sub_rev])
  have ht₁ : ∀ x, |h.output j z x - g.output j z x| ≤
      (L/m.H+L/δ₀)*((17*η*(τ/δ₀))*(2*m.H+1+6*δ₀)) := by
    rw [h.output_eq hj z, g.output_eq hj z]
    exact decision_change (d := h.stage j) (e := g.stage j) (z := restore W z)
      ht hd (by positivity : 0 ≤ 17*η*(τ/δ₀)) (h.decision_gap hj z) (g.decision_gap hj z)
      h₁ h₂ (m.probes _) m.pos hl hs (m.width.B*Real.sqrt τ) (m.C*(⌊A⌋₊:ℝ)*Real.sqrt τ)
  intro x
  exact (adjusted m (h.node j) (g.node j) (restore W z) (fun _ => m.input W F.grid ⌊A⌋₊ j (restore W z))
    (Real.sqrt_pos.mpr ht) hl hs ht₁ x).trans_eq (by unfold gateRate; ring)


include hj in
theorem update_scaled {η : ℝ} (hk : dist w.2.1.2.2 u.2.1.2.2*(F.pinned r₀).reserve ≤ η)
    (hv : ‖(F.pinned r₀).potentialAt j w z - (F.pinned r₁).potentialAt j u z‖ ≤ η) :
    ‖(F.pinned r₀).update j (h.mask j z) - (F.pinned r₀).update j (g.mask j z)‖ ≤ amplification m * η := by
  let L := switch_exists.choose
  have hh := switch_exists.choose_spec
  have hl : 0 ≤ L := hh.1.le
  let T := Screen.CutHeat.operator
    (div_pos (F.grid.pos (j+1)) (sq_pos_of_pos (F.pinned r₀).rolling_good.2.1.1))
    (Seed.χ_measurable τ) (Seed.χ_range τ)
  have he := (norm_nonneg _).trans hv
  have ht := F.grid.pos (j+1)
  have hM := q.setup.nonneg
  have hf : ‖T‖ ≤ 1 :=
    (Screen.CutHeat.of_radius (div_pos ht (sq_pos_of_pos (F.pinned r₀).rolling_good.2.1.1))
      (by positivity : 0 < Real.sqrt τ/20) (χ_measurable _) (χ_range _) (χ_inner ht)).contract
  have h₁ := multiplication_variation (h.mask j z) (g.mask j z)
    (mul_nonneg (mul_nonneg (gateRate_nonneg m hl) ht.le) he)
    (mask_scaled h g hj z hl hh.2 hk hv)
  refine (correction_variation q.setup.M τ T (Screen.multiplication (h.mask j z))
    (Screen.multiplication (g.mask j z))).trans
      ((mul_le_mul ?_ h₁ (norm_nonneg _) (by positivity : 0 ≤ q.setup.M/τ)).trans_eq ?_)
  · rw [ContinuousLinearMap.adjoint.norm_map,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hf).trans
      (mul_le_of_le_one_right (by positivity) hf)
  · change q.setup.M/τ * (gateRate m L*τ*η) = q.setup.M * gateRate m L * η
    field_simp
    ring

theorem history_scaled (hj : j ≤ F.grid.k) {η : ℝ} (hk : dist w.2.1.2.2 u.2.1.2.2*(F.pinned r₀).reserve ≤ η)
    (hv : ‖h.source.V (restore W z) - g.source.V (restore W z)‖ ≤ η) :
    ‖(F.pinned r₀).potentialAt j w z - (F.pinned r₁).potentialAt j u z‖ ≤ (1+amplification m)^j * η := by
  have hη := (norm_nonneg _).trans hv
  have hA := amplification_nonneg m
  induction j with
  | zero =>
    rw [pow_zero,one_mul,h.potential,g.potential]
    exact hv
  | succ k ih =>
    have hh := ih (Nat.le_of_succ_le hj)
    have h₁ : dist w.2.1.2.2 u.2.1.2.2*(F.pinned r₀).reserve ≤ (1+amplification m)^k * η :=
      hk.trans (le_mul_of_one_le_left hη (one_le_pow₀ (le_add_of_nonneg_right hA)))
    have ht := update_scaled h g hj z h₁ hh
    rw [h.evolve,g.evolve,add_sub_add_comm,pow_succ',mul_assoc,add_mul (1:ℝ),one_mul]
    exact (norm_add_le _ _).trans (add_le_add hh ht)



end ShapeGauges
end Critical.Shield.Method.Vary
end