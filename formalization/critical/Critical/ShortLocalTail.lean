import Critical.ShortLocalFactors

/-! The projection on N³w fixes the input support. At radius Mw
the exponential weight loses at most O(N³/M) there, and gains order
N⁴/M outside the middle ball. -/
noncomputable section
namespace Critical.ShortTest.ShortAt.Locality
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open Trajectory.FirstContact Decay RealAxis.HeatSymbol Shield.Alarm.Mass
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000

variable {l : C(UnitTorus,ℝ)} {S T : UnitTorusOperator} {δ κ w M N K c B : ℝ}

variable {E : Set UnitTorus} {v : ℝ} (hw : 0 < w)

def smallPrice (κ N w v : ℝ) := κ/v*(v + 2*Real.pi*(N^3*w))
def largePrice (κ N w v : ℝ) := κ/v*(2*(N^4*w)/3)

theorem weighted_input (hv : 0 < v) (hu : v ≤ 1) (hk : 0 < κ) (u : UnitTorusL2) :
    ‖Decay.weight (-radial 0 v κ) (cutWeight hw N u)‖ ≤
      Real.exp (smallPrice κ N w v)*‖u‖ := by
  have he (x : UnitTorus) (hx : x ∈ inputBall N w) :
      (-radial 0 v κ) x ≤ smallPrice κ N w v := by
    rw [Decay.radial,neg_neg]
    exact (screeningDistanceWeight_bounds 0 x hv hu hk.le).2.trans
      (mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left (show dist x 0 ≤ N^3*w from hx) (by positivity)) v)
        (by positivity))
  have hs : ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ inputBall N w → cutWeight hw N u x = 0 := by
    filter_upwards [cellProject_ae (inputBall N w) measurableSet_closedBall (weightOperator hw u)]
      with x hx h'
    exact hx.trans (Set.indicator_of_not_mem h' _)
  exact (norm_exponentialWeight_source_le _ he _ hs).trans
    (mul_le_mul_of_nonneg_left (((cutWeight hw N).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (cutWeight_norm hw))) (Real.exp_pos _).le)

theorem weighted_output (hv : 0 < v) (hu : v ≤ 1) (hk : 0 < κ)
    (hE : MeasurableSet E) (he : middleBall N w ⊆ E) (u : UnitTorusL2) :
    ‖u - cellProject E hE u‖ ≤
      Real.exp (-largePrice κ N w v) * ‖Decay.weight (-radial 0 v κ) u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub u (cellProject E hE u),cellProject_ae E hE u,
    torusMultiplication_coe (unitTorusExponentialWeight (-radial 0 v κ)) u] with x h₁ h₂ h₃
  rw [h₁,Pi.sub_apply,h₂,Decay.weight,h₃,norm_mul]
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx,sub_self,norm_zero]
    positivity
  have hd : N^4*w ≤ dist x 0 := le_of_not_ge (fun h => hx (he h))
  have hp : largePrice κ N w v ≤ (-radial 0 v κ) x := by
    rw [Decay.radial,neg_neg]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))
      (by norm_num : (0:ℝ) ≤ 3)) (by positivity : 0 ≤ κ/v)).trans
        (screeningDistanceWeight_bounds 0 x hv hu hk.le).1
  rw [Set.indicator_of_not_mem hx,sub_zero]
  change ‖u x‖ ≤ _ * (‖(Real.exp ((-radial 0 v κ) x):ℂ)‖*‖u x‖)
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,← mul_assoc,← Real.exp_add]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr (by linarith only [hp]))

theorem Pair.cut_bound (hv : 0 < v) (hu : v ≤ 1) (hk : 0 < κ)
    (hE : MeasurableSet E) (he : middleBall N w ⊆ E)
    (h : Pair (radial 0 v κ) T K) (u : UnitTorusL2) :
    ‖(T * cutWeight hw N) u - cellProject E hE ((T * cutWeight hw N) u)‖ ≤
      Real.exp (-largePrice κ N w v) * (K * (Real.exp (smallPrice κ N w v)*‖u‖)) :=
  (weighted_output hv hu hk hE he _).trans (mul_le_mul_of_nonneg_left
    ((h.growing _).trans (mul_le_mul_of_nonneg_left (weighted_input hw hv hu hk u) h.nn))
    (Real.exp_pos _).le)

end Critical.ShortTest.ShortAt.Locality
