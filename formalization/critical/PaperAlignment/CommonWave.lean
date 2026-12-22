import PaperAlignment.CommonFourier
import Critical.TangentFourthShape
import Critical.ClockProfilePredict

/-! Recover the Fourier tests of the unsmoothed field at the physical heat width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open TwoLoop.Return.Difference.Fourth
variable {G : KineticMatrix}

theorem wave_zero (p : Pair) : wave 0 p = 1 := by simp [wave,torusOperatorModeFn]

theorem wave_norm (k : Grid 4) (p : Pair) : ‖wave k p‖ = 1 := by
  simp [wave,torusOperatorModeFn,norm_prod,Circle.norm_coe]

theorem wave_distance (k : Grid 4) (p : Pair) : ‖wave k p - 1‖ ≤ cost k * dist p.1 p.2 := by
  have he : wave k p = compactTorusCharacter 1 k (p.1-p.2) := by
    rw [character,torusOperatorModeFn_sub,character,map_mul,starRingEnd_self_apply,wave]
  rw [he,← dist_sub_right p.1 p.2 p.2,sub_self]
  exact character_cost _ _

theorem wave_inverse (k : Grid 4) (p : Pair) : wave k p * wave (-k) p = 1 := by
  have he (d : Grid 4) : wave d p = compactTorusCharacter 1 d (p.1-p.2) := by
    rw [character,torusOperatorModeFn_sub,character,map_mul,starRingEnd_self_apply,wave]
  rw [he,he,← compactTorusCharacter_add_modes,add_neg_cancel,← he,wave_zero]

theorem wave_cosine (k : Grid 4) (p : Pair) :
    ‖1 - (wave k p + wave (-k) p)/2‖ ≤ cost k^2*dist p.1 p.2^2 := by
  rw [show 1 - (wave k p + wave (-k) p)/2 = (wave k p-1)*(wave (-k) p-1)/2 by
    linear_combination -(wave_inverse k p)/2]
  rw [norm_div,norm_mul,Complex.norm_ofNat]
  have h := mul_le_mul (wave_distance k p) (wave_distance (-k) p) (norm_nonneg _)
    (mul_nonneg (cost_nonneg _) dist_nonneg)
  rw [cost_neg,← sq,mul_pow] at h
  linarith only [h,mul_nonneg (sq_nonneg (cost k)) (sq_nonneg (dist p.1 p.2))]

def damp (G : KineticMatrix) (σ S : ℝ) (k : Grid 4) :=
  Real.exp (-(2*σ*S)*(matrixSymbol G k-1))

def cosine (G : KineticMatrix) (σ S : ℝ) (k : Grid 4) (p : Pair) :=
  (damp G σ S k : ℂ) - (wave k p + wave (-k) p)/2

def scaleCost (k : Grid 4) := 4*frequency k + cost k^2

theorem frequency_nn (k : Grid 4) : 0 ≤ frequency k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem cost_nn (k : Grid 4) : 0 ≤ scaleCost k := by
  have := frequency_nn k
  unfold scaleCost
  positivity

include hσ hu
theorem argument (hG : matrixCube G (1/8)) (hr : 0 ≤ r) (k : Grid 4) :
    0 ≤ 2*σ*r*(matrixSymbol G k-1) ∧
    2*σ*r*(matrixSymbol G k-1) ≤ 4*frequency k*r := by
  have hf := frequency_nn k
  have h := abs_le.mp (hG.bound (by norm_num) k)
  rw [show massiveFrequency 1 k = 1+frequency k from rfl] at h
  refine ⟨mul_nonneg (by positivity) (by linarith only [hf,h]),?_⟩
  have hx : matrixSymbol G k - 1 ≤ 2*frequency k := by linarith only [hf,h]
  refine (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*σ*r)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hu (mul_nonneg hf hr)]

theorem cosine_bound (hG : matrixCube G (1/8)) (hr : 0 ≤ r) (k : Grid 4) (p : Pair) :
    ‖cosine G σ r k p‖ ≤ scaleCost k*(r + dist p.1 p.2^2) := by
  obtain ⟨hl,hh⟩ := argument hσ hu hG hr k
  have he : ‖(damp G σ r k : ℂ) - 1‖ ≤ 4*frequency k*r := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,damp,neg_mul,
      Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl)))]
    linarith only [hh,Real.add_one_le_exp (-(2*σ*r*(matrixSymbol G k-1)))]
  exact (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans ((add_le_add he
    (wave_cosine k p)).trans (by
      unfold scaleCost
      linarith only [mul_nonneg (sq_nonneg (cost k)) hr,mul_nonneg (frequency_nn k) (sq_nonneg (dist p.1 p.2))]))

end Comparison
end Critical.Shield.Reset
