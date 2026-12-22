import Critical.TangentScale

/-! The two-sided estimate uses the actual norm ratios Wᵢ. The
quarter powers of each rounded block ratio are absorbed only once
in the fixed enlargement of the forcing factor. -/
noncomputable section
namespace Critical.Tangent
open Filter Topology
set_option maxHeartbeats 820000

structure Geometry (C n B : ℝ) where
  J : ℕ
  s : ℕ → ℝ
  A : ℝ
  a : ℝ
  R : ℝ
  g : ℝ
  ε : ℝ
  radius : ∀ i ≤ J, 0 < s i
  ratio : ∀ i < J, 16 ≤ s (i+1)/s i ∧ 2*C ≤ s (i+1)/s i ∧ s (i+1)/s i ≤ B^2
  loss : 0 ≤ R
  loss_le : R ≤ B^(1/8:ℝ)
  factor : 1 ≤ a
  fixed : a ≤ A
  inflate : ∀ i < J, a*(s (i+1)/s i)^(1/4:ℝ) ≤ A
  enlarge : R ≤ A
  small : A^10 ≤ n^(1/200:ℝ)
  coupling : 0 < g
  weak : g ≤ n^(-1/4:ℝ)
  init : ε ∈ Set.Icc (0:ℝ) (1/20)

namespace Geometry

variable {C n B : ℝ} (p : Geometry C n B)

def W (j : ℕ) := (p.s 0/p.s j)^(1/4:ℝ)
def step (j : ℕ) := p.s (j+1)/p.s j

theorem A_large : 1 ≤ p.A := p.factor.trans p.fixed

theorem positive (j : ℕ) (hj : j ≤ p.J) : 0 < p.W j :=
  Real.rpow_pos_of_pos (div_pos (p.radius 0 (Nat.zero_le _)) (p.radius j hj)) _

theorem step_large (i : ℕ) (hi : i < p.J) : 1 ≤ p.step i :=
  (by norm_num : (1:ℝ) ≤ 16).trans (p.ratio i hi).1

theorem step_pow (i : ℕ) (hi : i < p.J) :
    p.step i ^ (1/4:ℝ) * p.W (i+1) = p.W i := by
  have ha := p.radius 0 (Nat.zero_le _)
  have hb := p.radius i hi.le
  have hc := p.radius (i+1) hi
  rw [W,W,← Real.mul_rpow (zero_le_one.trans (p.step_large i hi)) (div_pos ha hc).le]
  congr 1
  unfold step
  field_simp
  ring

theorem shrink (i : ℕ) (hi : i < p.J) : 2*p.W (i+1) ≤ p.W i := by
  rw [← p.step_pow i hi]
  apply mul_le_mul_of_nonneg_right _ (p.positive _ hi).le
  have ht : 2 = ((2:ℝ)^4)^(1/4:ℝ) := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [ht]
  exact Real.rpow_le_rpow (by norm_num) ((by norm_num : (2:ℝ)^4 ≤ 16).trans
    (p.ratio i hi).1) (by norm_num)

theorem forward (i : ℕ) (hi : i < p.J) :
    2*C*(p.step i^2)⁻¹*p.W i ≤ p.W (i+1) := by
  have he := p.step_large i hi
  have hh := zero_lt_one.trans_le he
  have hv : p.step i ^ (1/4:ℝ) ≤ p.step i := Real.rpow_le_self_of_one_le he (by norm_num)
  rw [← p.step_pow i hi,← mul_assoc]
  refine mul_le_of_le_one_left (p.positive _ hi).le ?_
  rw [mul_right_comm,← div_eq_mul_inv,div_le_one (sq_pos_of_pos hh),sq]
  exact mul_le_mul (p.ratio i hi).2.1 hv (Real.rpow_nonneg hh.le _) hh.le

def budget (h : Ready C n B) : Budget where
  J := p.J
  W := p.W
  d i := (p.step i^2)⁻¹
  g := p.g
  a := p.a
  A := p.A
  C := C
  R := p.R
  b := B⁻¹
  ζ := n^(-1/8:ℝ)
  ε := p.ε
  origin := by rw [W,div_self (p.radius 0 (Nat.zero_le _)).ne',Real.one_rpow]
  weight := p.positive
  shrink := p.shrink
  scale i hi := ⟨inv_nonneg.mpr (sq_nonneg _),inv_le_one_of_one_le₀ (one_le_pow₀ (p.step_large i hi))⟩
  coupling := p.coupling
  factor := zero_le_one.trans p.factor
  large := p.A_large
  enlarge := p.fixed
  constant := h.constant
  loss := p.loss
  step := inv_nonneg.mpr (zero_le_one.trans h.ratio)
  seed := Real.rpow_nonneg (zero_le_one.trans h.large) _
  initial := p.init.1
  forward := p.forward
  force i hi := by
    rw [← p.step_pow i hi,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (p.inflate i hi) (p.positive _ hi).le
  perturb := by
    have hu := h.enlarged p.A_large p.small p.weak (by decide : 0 ≤ 10)
    rw [pow_zero,one_mul] at hu
    have he := mul_le_mul_of_nonneg_left hu h.constant
    have hp := Real.rpow_nonneg (zero_le_one.trans h.large) (-49/200:ℝ)
    linarith only [h.absorb,p.init.2,he,hp]
  absorb := by
    have hu := h.enlarged p.A_large p.small p.weak (by decide : 1 ≤ 10)
    rw [pow_one] at hu
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num)
      (add_nonneg zero_le_one h.constant))).trans h.absorb
  contract i hi := by
    have hz : 0 ≤ p.step i ^ (1/4:ℝ) :=
      Real.rpow_nonneg (zero_le_one.trans (p.step_large i hi)) _
    have hz' : p.step i ^ (1/4:ℝ) ≤ B^(1/2:ℝ) := by
      refine (Real.rpow_le_rpow (zero_le_one.trans (p.step_large i hi))
        (p.ratio i hi).2.2 (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq ?_
      rw [← Real.rpow_natCast_mul (zero_le_one.trans h.ratio)]
      norm_num
    have ha : p.a*p.step i ^ (1/4:ℝ) ≤ p.A := p.inflate i hi
    have hb := (le_mul_of_one_le_left hz p.factor).trans ha
    have he := h.contract p.A_large p.small p.coupling p.weak p.loss p.enlarge p.loss_le
      hz hz' hb ha (inv_le_one_of_one_le₀ (one_le_pow₀ (p.step_large i hi) (n := 2)))
    rw [← p.step_pow i hi,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right he (p.positive _ hi).le).trans_eq (by ring)

end Geometry
end Critical.Tangent
