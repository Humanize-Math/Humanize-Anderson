import Critical.SpatialStage

/-! The functions propagated down the dyadic path are the continuous
versions of the heat observations. The scalar term in the envelope
pays for the unscreened right hand side at every step. -/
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

def slope (o : Optic Z β) (t : ℝ) (i : ℕ) := o.ξ/(6*stepRadius t i)

def cash (o : Optic Z β) (A : ℝ) (i : ℕ) := (2*A+baseFactor o A) / 4^i

def readHeat (hG : matrixCube G (1/8)) (u : UnitTorusL2) (t : ℝ) (i : ℕ) :=
  value hG (stage_pos t i) u

def carried (o : Optic Z β) (hG : matrixCube G (1/8)) (u : UnitTorusL2) (A t : ℝ) :=
  U (slope o t) (cash o A) (readHeat hG u t)

theorem slope_pos (o : Optic Z β) (t : ℝ) (i : ℕ) : 0 < slope o t i :=
  div_pos o.hi (mul_pos (by norm_num) (step_pos _ _))

theorem slope_double (o : Optic Z β) (t : ℝ) (i : ℕ) :
    slope o t (i+1) = 2*slope o t i := by
  rw [slope,slope,← step_half t i]
  ring

theorem slope_small (o : Optic Z β) (t : ℝ) (i : ℕ) :
    slope o t i*width t i ≤ o.ξ/3 := by
  refine (mul_le_mul_of_nonneg_left (spread t i).2.2 (slope_pos o t i).le).trans_eq ?_
  have := step_pos t i
  unfold slope
  field_simp
  ring

theorem cash_nn (o : Optic Z β) (hβ : 0 < β) (hA : 0 ≤ A) (i : ℕ) :
    0 ≤ cash o A i := by
  have := base_nn o hβ hA
  unfold cash
  positivity

theorem cash_step (o : Optic Z β) (hβ : 0 < β) (hA : 0 ≤ A) (i : ℕ) :
    cash o A (i+1) ≤ cash o A i :=
  div_le_div_of_nonneg_left (by have := base_nn o hβ hA; positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ i))

theorem cash_fee (o : Optic Z β) (hA : 0 ≤ A) (t : ℝ) (i : ℕ) :
    baseFactor o A * (stepRadius t i ^ 2 / Real.exp t ^ 2) ≤ cash o A i - cash o A (i+1) := by
  have hh : stepRadius t i ^ 2 / Real.exp t ^ 2 = 3/(4^i*4) := by
    rw [step_sq,quarterTime,two_mul,Real.exp_add,pow_succ]
    field_simp
    ring
  rw [hh,cash,cash,pow_succ]
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity : 0 ≤ 2*A))
    (by positivity : 0 ≤ 3/((4:ℝ)^i*4))).trans_eq ?_
  ring

theorem cash_rhs (o : Optic Z β) (hβ : 0 < β) (hA : 0 ≤ A) (t : ℝ) (i : ℕ) :
    width t i ^ 2 * (A / Real.exp t ^ 2) ≤ cash o A i := by
  rw [width_sq,stage,two_mul t,Real.exp_add]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (a := 2*A) (base_nn o hβ hA)) (by positivity : 0 ≤ (4:ℝ)^i))
  field_simp
  ring

theorem finite_read (hG : matrixCube G (1/8)) (u : UnitTorusL2) (t : ℝ) (i : ℕ) :
    ∃ K : ℝ, ∀ x, ‖readHeat hG u t i x‖ ≤ K := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (value_continuous hG (stage_pos t i) u).norm.continuousOn
  exact ⟨_,fun y => hx (Set.mem_univ y)⟩

theorem Channel.image (h : Channel a W₀ j (Real.exp t) M hG)
    (o : Optic (Space Ω) β) (u : UnitTorusL2) (hA : 0 ≤ A) (ht : a.τ ≤ stage t i) :
    Image a o u (Real.exp t) (width t i) A (carried o hG u A t i) := by
  have hs := slope_pos o t i
  have hf := finite_read hG u t i
  refine ⟨h.small.shrink (width_pos t i) (width_le t i),?_,width_le t i,?_,?_⟩
  · rw [width_sq]
    linarith only [ht,stage_pos t i]
  · intro x
    exact (cash_rhs o q.beta hA t i).trans ((le_add_of_nonneg_left
      (norm_nonneg _)).trans (env_at hs.le hf x))
  · intro x
    refine ⟨_,slope_small o t i,?_⟩
    rw [h.symbol,width_sq,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    filter_upwards [value_ae hG (stage_pos t i) u] with y hy
    rw [← hy]
    exact (le_add_of_nonneg_right (cash_nn o q.beta hA i)).trans (env_ge hs.le hf x y)

def initialCost (o : Optic Z β) (A ξ : ℝ) :=
  o.C * convertCost ξ o.ξ * A + cash o A 0

theorem initial_nn (o : Optic Z β) (hβ : 0 < β) (hA : 0 ≤ A) (ξ : ℝ) :
    0 ≤ initialCost o A ξ :=
  add_nonneg (mul_nonneg (mul_nonneg o.hc (convert_nn _ _)) hA) (cash_nn o hβ hA 0)

theorem Channel.initial (h : Channel a W₀ j (Real.exp t) M hG)
    (o : Optic (Space Ω) β) (top : Top (a.pre j) z u (Real.exp t) ξ A)
    (hi : 0 ≤ ξ) (hA : 0 ≤ A) (x : UnitTorus) :
    carried o hG u A t 0 x ≤ initialCost o A ξ := by
  have hs := h.small.shrink h.pos (by linarith only [h.pos])
  apply env_le
  intro y
  refine add_le_add ((mul_le_of_le_one_left (norm_nonneg _)
    (window_unit (slope_pos _ _ _).le x y)).trans ?_) le_rfl
  have hh := W_convert h.pos hs.unit h.pos hs.unit (by linarith only [h.pos])
    hi o.hi (by positivity : 0 ≤ Real.exp t ^ 2*A) top.mass y
  have := o.hc
  refine ((o.smooth hs o.hi (le_max_right _ _)).observe hG (stage_pos t 0)
    (stage_top t).le y u).trans ((mul_le_mul_of_nonneg_left hh
      (div_nonneg o.hc (stage_pos _ _).le)).trans_eq ?_)
  rw [stage_top]
  field_simp
  ring

end Critical.Shield.Spatial
