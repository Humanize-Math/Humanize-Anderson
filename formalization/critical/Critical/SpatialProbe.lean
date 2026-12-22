import Critical.SpatialPacking
import Critical.ShortSpatialTail

/-! Local summability of the actual three-quarter heat test. -/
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

def probe (hw : 0 < w) (N : ℝ) (p : Record.Box) :=
  Sides.T (quarter w p) (cutWeight hw N)

theorem cut_decay (hw : Small w) (hk : 0 < κ) (N : ℝ) (x : UnitTorus) (u : UnitTorusL2) :
    W x w κ (cutWeight hw.pos N u) ≤
      OffBall.Source.loss (2*κ/3) * decay w 10 0 x * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hh : ∀ᵐ y ∂ν, weightOperator hw.pos u y = (weight₁₀ w y:ℂ)*u y :=
    torusMultiplication_coe ⟨_,Complex.continuous_ofReal.comp (weight_cont hw.pos)⟩ _
  filter_upwards [hh,cellProject_ae (inputBall N w) measurableSet_closedBall
    (weightOperator hw.pos u),
    torusMultiplication_coe (unitTorusExponentialWeight (radial x w κ))
      (cutWeight hw.pos N u)] with y hy h₀ he
  rw [Decay.weight,he,cutWeight,ContinuousLinearMap.mul_apply,ShortAt.projection,h₀]
  by_cases hm : y ∈ inputBall N w
  swap
  · rw [Set.indicator_of_not_mem hm,mul_zero,norm_zero]
    exact mul_nonneg (mul_nonneg (OffBall.Source.loss_nonneg _)
      (decay_pos hw.pos _ _ _).le) (norm_nonneg _)
  rw [Set.indicator_of_mem hm,hy,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (weight_pos hw.pos y).le,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change ‖(Real.exp (radial x w κ y):ℂ)‖ * _ ≤ _
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact moved_weight hw hk x y

theorem quarter_eq (hw : 0 < w) (p : Record.Box) :
    quarter w p = heat (HeatVectors.a p) (w^2/4) := by
  ext u : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [HeatVectors.quarter,torusFourierMultiplier_repr,HeatVectors.price,← Real.exp_neg,
    heat_repr _ (by positivity : 0 < w^2/4),freeHeatSymbol]
  congr 3
  ring

theorem Smooth.triple (h : Smooth w κ C) (hw : 0 < w) (p : Record.Box)
    (x : UnitTorus) (u : UnitTorusL2) :
    W x w κ (quarter w p (quarter w p (quarter w p u))) ≤ (2*C)^3*W x w κ u := by
  rw [quarter_eq hw]
  have ht := h.heat_bound (hG := p.cube) (by positivity : 0 < w^2/4)
    (by linarith only [sq_nonneg w]) x
  have := h.nn
  exact (ht _).trans ((mul_le_mul_of_nonneg_left ((ht _).trans
    (mul_le_mul_of_nonneg_left (ht _) (by positivity))) (by positivity)).trans_eq (by ring))

def probeCost (κ C : ℝ) :=
  Real.exp (κ*(1+2*Real.pi*1)) * (2*C)^3 * OffBall.Source.loss (2*κ/3)

theorem probeCost_nn (κ : ℝ) (hc : 0 ≤ C) : 0 ≤ probeCost κ C :=
  mul_nonneg (by positivity) (OffBall.Source.loss_nonneg _)

theorem cell_probe (h : Smooth w κ C) (hw : Small w) (hk : 0 < κ)
    (p : Record.Box) (N : ℝ) {E : Set UnitTorus} (hE : MeasurableSet E)
    (hx : E ⊆ Metric.closedBall x w) :
    ‖cellProject E hE * probe hw.pos N p‖ ≤ probeCost κ C * decay w 10 0 x := by
  have hn := probeCost_nn κ h.nn
  have hc := h.nn
  have hd := (decay_pos hw.pos 10 0 x).le
  apply op_unit _ (mul_nonneg hn hd)
  intro u hu
  rw [ContinuousLinearMap.mul_apply]
  refine (cell_inner hE hw hk.le (v := 1) (x := x) (by simpa only [one_mul] using hx) _).trans ?_
  simp only [probe,Sides.T,Sides.A,ContinuousLinearMap.mul_apply]
  refine (mul_le_mul_of_nonneg_left ((h.triple hw.pos p x _).trans
    (mul_le_mul_of_nonneg_left (cut_decay hw hk N x u) (by positivity)))
    (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_of_le_one_right (mul_nonneg hn hd) hu)
  unfold probeCost
  exact le_of_eq (by ring)

end Critical.Shield.Spatial
