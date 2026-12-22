import Critical.ClockShiftEven

/-! Polarization in physical reciprocal-lattice coordinates. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes Matrix MeasureTheory Set
set_option maxHeartbeats 450000

variable {G : KineticMatrix} {k l : Grid 4} {t ρ : ℝ}

def cross (G : KineticMatrix) (t : ℝ) (k l : Grid 4) :=
  2*t*(periodicFrequency 1 l ⬝ᵥ (G *ᵥ periodicFrequency 1 k))

theorem polar (hs : ∀ i j, G i j = G j i) (x y : Fin 4 → ℝ) (a : ℝ) :
    matrixForm G (a • x+y) =
      a^2*matrixForm G x+matrixForm G y + 2*a*(x ⬝ᵥ (G *ᵥ y)) := by
  have he : (∑ i, ∑ j, G i j*y i*x j) = ∑ i, ∑ j, G i j*x i*y j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs j i]
    ring
  have eq : matrixForm G (a • x+y) =
      a^2*matrixForm G x+matrixForm G y +
        a*(∑ i, ∑ j, G i j*y i*x j) + a*(∑ i, ∑ j, G i j*x i*y j) := by
    simp only [matrixForm,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hf : (x ⬝ᵥ (G *ᵥ y)) = ∑ i, ∑ j, G i j*x i*y j := by
    simp [Matrix.mulVec,dotProduct,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]
  rw [eq,he,hf]
  ring

theorem form_nonneg (hG : matrixCube G (1/8)) (x : Fin 4 → ℝ) :
    0 ≤ matrixForm G x :=
  (div_nonneg (squareSum_nonneg x) (by norm_num : (0:ℝ) ≤ 2)).trans (hG.elliptic x).1

theorem arg_add (hs : ∀ i j, G i j = G j i) (t : ℝ) (k l : Grid 4) :
    arg G t (l+k) = arg G t l+(arg G t k+cross G t k l) := by
  have he : periodicFrequency 1 (l+k) = (1:ℝ) • periodicFrequency 1 l+periodicFrequency 1 k := by
    ext i
    simp [periodicFrequency,gridPoint,mul_add]
  rw [arg,he,polar hs]
  unfold arg cross
  ring

theorem arg_sub (hs : ∀ i j, G i j = G j i) (t : ℝ) (k l : Grid 4) :
    arg G t (l-k) = arg G t l+(arg G t k-cross G t k l) := by
  have he : periodicFrequency 1 (l-k) = -((-1:ℝ) • periodicFrequency 1 l+periodicFrequency 1 k) := by
    ext i
    simp [periodicFrequency,gridPoint,mul_sub]
    ring
  have hh (x : Fin 4 → ℝ) : matrixForm G (-x) = matrixForm G x := by
    simp [matrixForm]
  rw [arg,he,hh,polar hs]
  unfold arg cross
  ring

theorem cross_bound (hG : matrixCube G (1/8)) (hs : ∀ i j, G i j = G j i)
    (hρ : 0 < ρ) (ht : t = ρ^2) (k l : Grid 4) :
    |cross G t k l| ≤ ρ*(arg G t l+axisValue G k) := by
  have he (a : ℝ) := form_nonneg hG (a • periodicFrequency 1 l+periodicFrequency 1 k)
  have hh (a : ℝ) := mul_nonneg hρ.le (he a)
  have ha := hh ρ
  have hb := hh (-ρ)
  rw [polar hs] at ha hb
  rw [abs_le]
  unfold cross arg axisValue
  rw [ht]
  constructor <;> linarith only [ha,hb]

theorem evenSlope_eq (G : KineticMatrix) (t : ℝ) (k l : Grid 4) :
    gauss G t 1 l * evenSlope (arg G t l) (arg G t k) (cross G t k l) =
      t*slope G t k l := by
  rw [evenSlope,slope,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro q _
  dsimp only
  unfold evenEntry slopeEntry insertion gauss
  rw [show -(1+q*(1/2))*arg G t l = -1*arg G t l + -(q*arg G t l/2) by ring,Real.exp_add]
  unfold arg axisValue cross
  rw [axisMatrix_form]
  ring

end Critical.TwoLoop.Quadrature

