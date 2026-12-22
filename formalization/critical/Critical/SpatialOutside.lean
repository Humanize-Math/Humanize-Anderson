import Critical.SpatialProbe

/-! The part outside the large box is estimated by reversing the heat
probe, starting in the exterior and ending on its input ball. -/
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

open HeatVectors

theorem probe_norm (hw : 0 < w) (N : ℝ) (p : Record.Box) : ‖probe hw N p‖ ≤ 1 :=
  Sides.T_norm (quarter_norm w p) (cutWeight_norm hw)

private theorem adj_prod (U V : UnitTorusOperator) : (U*V).adjoint = V.adjoint * U.adjoint :=
  ContinuousLinearMap.adjoint_comp U V

theorem adjoint_probe (h : Smooth w κ C) (hw : Small w) (hk : 0 ≤ κ)
    (N : ℝ) (p : Record.Box) (f : UnitTorusL2) :
    ‖(probe hw.pos N p).adjoint f‖ ≤
      Real.exp (κ*(1+2*Real.pi*N^3))*((2*C)^3*W 0 w κ f) := by
  simp only [probe,Sides.T,Sides.A,cutWeight,adj_prod,quarter_adjoint,
    ShortAt.projection,cellProject_adjoint,ContinuousLinearMap.mul_apply]
  have hh : ‖(weightOperator hw.pos).adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact weight_norm _
  refine (le_trans (ContinuousLinearMap.le_opNorm _ _)
    (mul_le_of_le_one_left (norm_nonneg _) hh)).trans ?_
  refine (cell_inner measurableSet_closedBall hw hk (x := 0) (v := N^3) (Set.Subset.refl _)
    _).trans ?_
  exact mul_le_mul_of_nonneg_left (h.triple hw.pos p 0 f) (Real.exp_pos _).le

theorem probe_outside (h : Smooth w κ C) (hw : Small w) (hk : 0 ≤ κ)
    (hn : 1 ≤ N) (p : Record.Box) :
    let T := probe hw.pos N p
    ‖T-cellProject (box N w) measurableSet_closedBall*T‖ ≤
      2*(2*C)^3*Real.exp (-(κ*N^3)) := by
  have hc := h.nn
  let e := box N w
  have he : MeasurableSet e := measurableSet_closedBall
  let P := cellProject e he
  let T := probe hw.pos N p
  have hh : ‖T-P*T‖ = ‖T.adjoint-T.adjoint*P‖ := by
    rw [← ContinuousLinearMap.adjoint.norm_map (T-P*T),map_sub,adj_prod]
    simp only [P,cellProject_adjoint]
  change ‖T-P*T‖ ≤ _
  rw [hh]
  apply op_unit _ (by positivity)
  intro u hu
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,← map_sub]
  have ho : ∀ᵐ y ∂ν, y ∈ Metric.closedBall (0:UnitTorus) ((24*N^3)*w) → (u-P u) y = 0 := by
    filter_upwards [Lp.coeFn_sub u (P u),cellProject_ae e he u] with y hy hp hm
    rw [hy,Pi.sub_apply,show P u y = u y from hp.trans (Set.indicator_of_mem hm _),sub_self]
  have hu' : ‖u-P u‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add hu ((cell_contraction he u).trans hu)).trans_eq
      (by norm_num))
  have hl : Real.exp (κ*(1+2*Real.pi*N^3))*Real.exp (-(κ*2*(24*N^3)/3)) ≤
      Real.exp (-(κ*N^3)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    have h₀ : 1 ≤ N^3 := one_le_pow₀ hn
    have hh : 1+2*Real.pi*N^3-2*(24*N^3)/3 ≤ -N^3 := by
      linarith only [h₀,mul_le_mul_of_nonneg_right Real.pi_le_four (zero_le_one.trans h₀)]
    linarith only [mul_le_mul_of_nonneg_left hh hk]
  refine (adjoint_probe h hw hk N p _).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((cell_outer hw hk ho).trans
    (mul_le_mul_of_nonneg_left hu' (by positivity))) (by positivity)) (by positivity)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hl (by positivity))

end Critical.Shield.Spatial
