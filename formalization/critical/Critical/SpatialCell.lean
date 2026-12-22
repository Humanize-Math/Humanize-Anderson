import Critical.SpatialForcing
import Critical.ShortBlock

/-! Stopping the heat path at the desired cell width gives a
quarter power of the ratio of scales. No passage to point values
of the unsmoothed solution is needed. -/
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

open ShortTest.ShortAt

theorem depth (hv : 0 < v) (ht : v ≤ Real.exp t) (hu : Real.exp t ≤ 1) :
    ∃ k : ℕ, (∀ i ≤ k, v^2 ≤ stage t i) ∧ v < width t k ∧ width t k ≤ 8*v := by
  have he : Real.exp (-3*(-Real.log (v^2)/3)) ≤ v^2 := by
    rw [show -3*(-Real.log (v^2)/3) = Real.log (v^2) by ring,Real.exp_log (sq_pos_of_pos hv)]
  obtain ⟨k,_,hs,hw⟩ := final_index he (pow_le_pow_left₀ hv.le ht 2) hu
  rw [Real.sqrt_sq hv.le] at hw
  refine ⟨k,hs,?_,hw⟩
  apply (sq_lt_sq₀ hv.le (width_pos _ _).le).mp
  rw [width_sq]
  linarith only [hs k le_rfl,sq_pos_of_pos hv]

theorem depth_growth (hβ : β ≤ 1) (hv : 0 < v) (hi : v^2 ≤ stage t i) :
    Real.exp (2*speed β*i) ≤ (Real.exp t/v)^(1/4:ℝ) := by
  have he : (2:ℝ)^i ≤ Real.exp t/v := by
    rw [le_div_iff₀ hv,← sq_le_sq₀ (by positivity) (Real.exp_pos _).le,
      mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
    rw [stage,two_mul,Real.exp_add,le_div_iff₀ (by positivity)] at hi
    norm_num
    linarith only [hi]
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) he (by norm_num : (0:ℝ) ≤ 1/4))
  have hs : Real.exp (8*speed β) ≤ 2 := by
    have hh := Real.add_one_le_exp (-(8*speed β))
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at hh
    have hl : 1/2 ≤ -(8*speed β)+1 := by unfold speed; linarith
    linarith only [hh,mul_le_mul_of_nonneg_right hl (Real.exp_pos (8*speed β)).le]
  have hg := pow_le_pow_left₀ (Real.exp_pos _).le hs i
  rw [← Real.exp_nat_mul] at hg
  refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow
    (Real.exp_pos _).le hg (by norm_num : (0:ℝ) ≤ 1/4))
  rw [← Real.exp_mul]
  congr 1
  ring

theorem project_cell {E : Set UnitTorus} (hE : MeasurableSet E)
    (hx : E ⊆ Metric.closedBall x v) (hs : Small s) (hv : v < s) (hk : 0 ≤ κ)
    (hh : W x s κ u ≤ s^2*T) :
    ‖cellProject E hE u‖ ≤ Real.exp (κ*(1+2*Real.pi)) * (s^2*T) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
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
  refine (screeningDistanceWeight_bounds x y hs.pos hs.unit hk).2.trans ?_
  have hl := (Metric.mem_closedBall.mp (hx he)).trans hv.le
  have := hs.pos
  exact (mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*Real.pi)) s)
    (by positivity : 0 ≤ κ/s)).trans_eq (by field_simp; ring)

end Critical.Shield.Spatial
