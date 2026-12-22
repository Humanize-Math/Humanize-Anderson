import Critical.SpatialOutside

/-! The exterior error decays faster than any power required by the block test. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}
open ShortTest ShortTest.ShortAt
variable {c R : ℝ} {a₀ : RealAxis.HeatSymbol} {U V : UnitTorusOperator}
  {y y' : Contact Z β}

variable {k : ℕ} {Y : ℕ → Contact (Space Ω) β}
theorem tail_discard (hk : 0 < κ) (hC : 0 ≤ C) :
    ∀ᶠ N : ℝ in atTop,
    20 ≤ N ∧ C * Real.exp (-(κ*N^3))*Real.exp (2*N) ≤ N^(-2:ℝ) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℝ) 1 zero_lt_one).const_mul
    (C)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop (20:ℝ),
    eventually_ge_atTop (3/κ)] with N hN h₁ h₂
  have hn : 1 ≤ N := by linarith
  have hp := zero_lt_one.trans_le hn
  have hc : 3*N ≤ κ*N^3 := by
    have hh := (div_le_iff₀' hk).mp h₂
    have hd := mul_le_mul_of_nonneg_right hh hp.le
    rw [mul_assoc,← sq] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (by decide : 2 ≤ 3)) hk.le)
  refine ⟨h₁,?_⟩
  rw [mul_assoc,← Real.exp_add,Real.rpow_neg hp.le,← one_div,le_div_iff₀ (by positivity)]
  have he := Real.exp_le_exp.mpr (show -(κ*N^3)+2*N ≤ -1*N by linarith only [hc])
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (hC)) (by positivity)).trans ?_
  exact le_trans (le_of_eq (by ring)) hN.le

theorem Chain.test_small (h : Chain a z k w κ K Y) : Small w := by
  have hh : k+0 ≤ a.r.k := h.ladder.level.le
  have he := h.ladder.test hh
  have ht := h.small _ hh
  exact ⟨h.ladder.positive,he.trans ht.unit,
    (mul_le_mul_of_nonneg_left he (by positivity)).trans ht.pi⟩

theorem Chain.R_bound (h : Chain a z k w κ K Y) (i : ℕ) (hi : k+i ≤ a.r.k) :
    ‖ShortLift.R w ((Y i).G z)‖ ≤ Real.exp (2*a.N)*(1/β) := by
  have hp := h.ladder.positive
  have hr : (w^2)⁻¹ ≤ Real.exp (2*a.N) := by
    rw [← one_div,div_le_iff₀ (sq_pos_of_pos hp)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le h.terminal 2) (Real.exp_pos _).le)
    rw [sq,← Real.exp_add,← Real.exp_add,Real.one_le_exp_iff]
    linarith
  have hu : ‖(Y i).G z‖ ≤ 1/β := by
    refine le_trans (show ‖(Y i).G z‖ ≤ (Y i).S/β from ((Y i).solve z).choose_spec.2) ?_
    rw [(h.start i hi).time]
    exact div_le_div_of_nonneg_right
      (pow_le_one₀ (h.ladder.pos i).le (h.small i hi).unit) q.beta.le
  refine (reduced_norm (((w^2)⁻¹:ℝ):ℂ) ((Y i).G z)).trans ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul hr hu (norm_nonneg _) (Real.exp_pos _).le

def outsideFee (β C : ℝ) := 8*(2*C)^3/β
theorem outsideFee_nn (hβ : 0 < β) (hC : 0 ≤ C) : 0 ≤ outsideFee β C := by
  unfold outsideFee
  positivity

theorem Chain.outside (h : Chain a z k w κ K Y) (hs : Smooth w d C) (hd : 0 < d)
    (ht : outsideFee β C * Real.exp (-(d*a.N^3))*Real.exp (2*a.N) ≤ a.N^(-2:ℝ))
    (p : Record.Box) :
    let T := probe h.ladder.positive a.N p
    let U := cellProject (box a.N w) measurableSet_closedBall * T
    (‖T‖+‖U‖)*‖T-U‖*‖ShortLift.R w ((Y (a.r.k-k)).G z) -
       ShortLift.R w ((Y 0).G z)‖ ≤ 1*a.N^(-1/50:ℝ) := by
  let T := probe h.ladder.positive a.N p
  let U := cellProject (box a.N w) measurableSet_closedBall * T
  have h₀ := h.ladder.level
  have h₁ : ‖T‖ ≤ 1 := probe_norm h.ladder.positive a.N p
  have h₂ : ‖U‖ ≤ 1 := op_unit _ zero_le_one fun f hf =>
    (cell_contraction (E := box a.N w) measurableSet_closedBall (T f)).trans ((T.le_of_opNorm_le h₁ _).trans
      ((one_mul _).trans_le hf))
  have h₃ : ‖T-U‖ ≤ 2*(2*C)^3*Real.exp (-(d*a.N^3)) :=
    probe_outside hs h.test_small hd.le h.ladder.large p
  have h₄ := (norm_sub_le _ _).trans (add_le_add
    (h.R_bound (a.r.k-k) (by omega)) (h.R_bound 0 (by omega)))
  have hb := q.beta
  have hc := hs.nn
  refine (mul_le_mul (mul_le_mul (add_le_add h₁ h₂) h₃ (norm_nonneg _) (by norm_num))
    h₄ (norm_nonneg _) (by positivity)).trans ?_
  rw [one_mul]
  refine le_trans (le_trans ?_ ht)
    (Real.rpow_le_rpow_of_exponent_le h.ladder.large (by norm_num))
  unfold outsideFee
  exact le_of_eq (by ring)

end Critical.Shield.Spatial
