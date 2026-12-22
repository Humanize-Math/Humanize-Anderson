import Critical.SpatialMigration

/-! A multiplication supported beyond a ball has exponentially
small norm when observed from a cell inside the ball. -/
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

variable {E F : Set UnitTorus} {hE : MeasurableSet E} {hF : MeasurableSet F}

theorem cell_contraction (hE : MeasurableSet E) (u : UnitTorusL2) :
    ‖cellProject E hE u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cellProject_ae E hE u] with y hy
  rw [hy]
  by_cases h : y ∈ E <;> simp [h]

theorem cell_inner (hE : MeasurableSet E) (hs : Small s) (hk : 0 ≤ κ)
    (hx : E ⊆ Metric.closedBall x (v*s)) (u : UnitTorusL2) :
    ‖cellProject E hE u‖ ≤ Real.exp (κ*(1+2*Real.pi*v))*W x s κ u := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [cellProject_ae E hE u,
    torusMultiplication_coe (unitTorusExponentialWeight (radial x s κ)) u] with y hy h₀
  rw [hy]
  by_cases he : y ∈ E
  swap
  · rw [Set.indicator_of_not_mem he,norm_zero]
    positivity
  rw [Set.indicator_of_mem he,Decay.weight,h₀,norm_mul]
  change ‖u y‖ ≤ _ * (‖(Real.exp (-screeningDistanceWeight x s κ y):ℂ)‖ * ‖u y‖)
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,← mul_assoc]
  apply le_mul_of_one_le_left (norm_nonneg _)
  rw [← Real.exp_add,Real.one_le_exp_iff,← sub_eq_add_neg,sub_nonneg]
  have hl := Metric.mem_closedBall.mp (hx he)
  have := hs.pos
  exact (screeningDistanceWeight_bounds x y hs.pos hs.unit hk).2.trans
    ((mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*Real.pi)) s)
       (by positivity : 0 ≤ κ/s)).trans_eq (by field_simp; ring))

theorem cell_outer (hs : Small s) (hk : 0 ≤ κ)
    (hu : ∀ᵐ y ∂ν, y ∈ Metric.closedBall x (R*s) → u y = 0) :
    W x s κ u ≤ Real.exp (-(κ*2*R/3))*‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hu,torusMultiplication_coe
    (unitTorusExponentialWeight (radial x s κ)) u] with y hy h₀
  rw [Decay.weight,h₀,norm_mul]
  by_cases he : y ∈ Metric.closedBall x (R*s)
  · rw [hy he,norm_zero,mul_zero,mul_zero]
  change ‖(Real.exp (-screeningDistanceWeight x s κ y):ℂ)‖ * ‖u y‖ ≤ _
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ?_)) (norm_nonneg _)
  have hl : R*s ≤ dist y x := (lt_of_not_ge he).le
  have := hs.pos
  refine le_trans ?_ (screeningDistanceWeight_bounds x y hs.pos hs.unit hk).1
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2))
      (by norm_num : (0:ℝ) ≤ 3)) (by positivity : 0 ≤ κ/s))
  field_simp
  ring

theorem removed (hs : Small s) (hk : 0 ≤ κ)
    (hV : V.adjoint = V)
    (h₀ : ∀ u : UnitTorusL2, (∀ᵐ y ∂ν, y ∉ Metric.closedBall x (R*s) → u y = 0) → V u = 0)
    (u : UnitTorusL2) :
    W x s κ (V u) ≤ Real.exp (-(κ*2*R/3))*‖V u‖ := by
  let e := Metric.closedBall x (R*s)
  have he : MeasurableSet e := measurableSet_closedBall
  have hh : V * cellProject e he = 0 := by
    ext f : 1
    apply h₀
    filter_upwards [cellProject_ae e he f] with p hp hn
    exact hp.trans (Set.indicator_of_not_mem hn _)
  have ht := congrArg (fun T : UnitTorusOperator => T.adjoint) hh
  change (V * cellProject e he).adjoint = ContinuousLinearMap.adjoint (0 : UnitTorusOperator) at ht
  rw [show (V * cellProject e he).adjoint = (cellProject e he).adjoint * V.adjoint
    from ContinuousLinearMap.adjoint_comp _ _,cellProject_adjoint,hV,map_zero] at ht
  have hu : cellProject e he (V u) = (0:UnitTorusL2) :=
    DFunLike.congr_fun ht u
  refine cell_outer hs hk ?_
  have hz : ⇑(cellProject e he (V u)) =ᵐ[ν] (0 : UnitTorus → ℂ) := by
    rw [hu]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [cellProject_ae e he (V u),hz] with y hy h₂ h₃
  rw [hy,Set.indicator_of_mem h₃] at h₂
  exact h₂

end Critical.Shield.Spatial
