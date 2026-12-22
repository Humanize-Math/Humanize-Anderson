import Critical.TransitFrozenSensor

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFrozenLevelInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
theorem frozen_level_bound (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input) (D : Op)
    (S : Set UnitTorus) (p : H) (hp : Local.reading (decisionMatrix) (h.frozenLayer j z) τ S p ≤ K) :
    |Frozen.Reference.slope h (decisionMatrix) j z v D S p| ≤
      2*(K+1)*formPrice τ (δ₀) (q.setup.potential/s.startTime) v D := by
  have ht := s.grid.pos (j+1)
  have hc : 0 < (δ₀) := mul_pos (by norm_num) q.setup.pos
  have hg : Screen.Lower (decisionMatrix) (Screen.form (h.frozenLayer j z)) τ (δ₀) :=
    h.frozen_sensor hj (restore W z)
  let f := (Local.maximizing S p ht hc hg).choose
  have hf : Local.Maximizing (decisionMatrix) (h.frozenLayer j z) τ S p f :=
    (Local.maximizing S p ht hc hg).choose_spec
  have hm := div_nonneg q.setup.bound s.startTime_pos.le
  let R := formPrice τ (δ₀) (q.setup.potential/s.startTime) v D
  have hR : 0 ≤ R := formPrice_nonneg ht hc hm _ _
  let Q (n : ℕ) := -Screen.form (insertion v D) (f n)
  have hr := (Frozen.Reference.relative h hj z h.frozen_above v D).cauchy ht hc hg hR hf
  have h₁ : Tendsto Q atTop (𝓝 (limUnder atTop Q)) := hr.tendsto_limUnder
  let V := Local.value (decisionMatrix) (h.frozenLayer j z) τ S p
  have h₂ : V ≤ K*τ := (div_le_iff₀ ht).mp hp
  have h₃ : |limUnder atTop Q| ≤ R*(2*(V+τ)) := by
    refine le_of_tendsto h₁.abs ?_
    filter_upwards [hf.2.eventually (lt_mem_nhds (sub_lt_self V ht))] with n hn
    have hu : Local.close (decisionMatrix) (h.frozenLayer j z) τ S p (f n) τ :=
      ⟨hf.1 n,by exact (sub_le_comm.mp (le_of_lt hn))⟩
    have he := Frozen.Reference.relative h hj z h.frozen_above v D (f n)
    unfold Q
    rw [abs_neg]
    exact he.trans (mul_le_mul_of_nonneg_left (hu.bounded ht hc hg) hR)
  rw [Frozen.Reference.slope,Local.derivative,dif_pos (And.intro ht (And.intro hc hg)),abs_div,abs_of_pos ht]
  refine (div_le_iff₀ ht).mpr (h₃.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add h₂ le_rfl) (by norm_num)) hR).trans_eq ?_))
  unfold R
  ring

private theorem score_first_bound {n : ℕ} [NeZero n] {L R : ℝ} (hL : 0 ≤ L)
    (hs : Switch L) (hh : 0 < R) (x u : Fin n → ℝ) :
    ‖fderiv ℝ (first R) (score x) (fderiv ℝ score x u)‖ ≤ L/R * ‖u‖ := by
  have hp : LipschitzWith 1 (score (m := n)) := LipschitzWith.of_dist_le_mul fun a b => by
    rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm]
    exact score_stable a b fun i => (norm_le_pi_norm (a-b) i)
  have he : ‖fderiv ℝ score x‖ ≤ 1 := norm_fderiv_le_of_lipschitz ℝ hp
  have hl : LipschitzWith ⟨L/R,by positivity⟩ (first R) :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq,Real.dist_eq]
      refine (hs _ _).trans ?_
      rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hh]
      change L*(|a-b|/R) ≤ L/R*|a-b|
      exact le_of_eq (by ring)
  have hf : ‖fderiv ℝ (first R) (score x)‖ ≤ L/R := norm_fderiv_le_of_lipschitz ℝ hl
  exact ((fderiv ℝ (first R) (score x)).le_opNorm _).trans
    (mul_le_mul hf (((fderiv ℝ score x).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) he)) (norm_nonneg _) (by positivity))

/-- The saturating score bounds all active derivatives, including for families
of probes with no uniform norm bound in the observation center. -/
theorem frozen_output_bound (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input) (D : Op) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖h.frozenOutputRate j z v D x‖ ≤ C := by
  have ht := s.grid.pos (j+1)
  have hm := div_nonneg q.setup.bound s.startTime_pos.le
  let R := formPrice τ (δ₀) (q.setup.potential/s.startTime) v D
  have hR : 0 ≤ R := formPrice_nonneg ht (hd₀) hm _ _
  have hh := m.pos
  obtain ⟨L,hL,hS⟩ := switch_exists
  refine ⟨L/m.H * (2*(2*m.H+1+1)*R),by positivity,?_⟩
  intro x
  rcases le_or_gt (2*m.H) (score (h.frozenVector j z x)) with h₁|h₁
  · have hs : IsLocalMax (first m.H) (score (h.frozenVector j z x)) := by
      refine .of_forall fun y => ?_
      rw [first_on hh h₁]
      exact Real.smoothTransition.le_one _
    rw [frozenOutputRate,hs.fderiv_eq_zero,ContinuousLinearMap.zero_apply,norm_zero]
    positivity
  refine (score_first_bound hL.le hS hh _ _).trans (mul_le_mul_of_nonneg_left ?_
    (by positivity))
  rw [pi_norm_le_iff_of_nonempty]
  intro i
  rw [Real.norm_eq_abs]
  exact h.frozen_level_bound hj z v D _ _ (by
    change h.frozenVector j z x i ≤ 2*m.H+1
    linarith only [h₁,score_lower (h.frozenVector j z x) i])

end Room

end Gauge
end Critical.Shield.Method.Vary
