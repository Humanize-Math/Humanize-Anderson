import Critical.CapHold

/-! A Lipschitz bound along a strip suffices for transport. Interpolate
the two actual endpoint measurements linearly for the variation
calculation. At equal times all variation is charged to the jump. -/
noncomputable section
namespace Critical.Cap
open Set
set_option maxHeartbeats 260000

def linearSpeed (a b x y : ℝ) := (y-x)/(b-a)

def linearPiece (a b x y t : ℝ) := x+(t-a)*linearSpeed a b x y

theorem linear_end {a b x y V : ℝ} (h : |y-x| ≤ V*(b-a)) :
    linearPiece a b x y b = y := by
  by_cases he : b = a
  · rw [he,sub_self,mul_zero] at h
    have hh := sub_eq_zero.mp (abs_nonpos_iff.mp h)
    simp [linearPiece,he,hh]
  rw [linearPiece,linearSpeed,mul_div_cancel₀ _ (sub_ne_zero.mpr he)]
  ring

theorem linear_deriv {a b x y V : ℝ} (h : |y-x| ≤ V*(b-a)) (t : ℝ) (ht : t ∈ Ioo a b) :
    HasDerivAt (linearPiece a b x y) (linearSpeed a b x y) t ∧ |linearSpeed a b x y| ≤ V := by
  have hp := sub_pos.mpr (ht.1.trans ht.2)
  constructor
  · simpa only [one_mul,linearPiece] using
      ((((hasDerivAt_id' t).sub_const a).mul_const (linearSpeed a b x y)).const_add x)
  rw [linearSpeed,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact h

def HeldMean.of_variation {L₀ L₁ V J : ℝ} (k : ℕ) (t z y : ℕ → ℝ)
    (h₀ : t 0 = -L₀) (h₁ : t k = -L₁) (hm : Monotone t)
    (hv : ∀ i < k, |y i-z i| ≤ V*(t (i+1)-t i))
    (hj : ∀ i < k, |z (i+1)-y i| ≤ J) :
    HeldMean L₀ L₁ (z 0) (z k) where
  k := k
  t := t
  start := h₀
  stop := h₁
  mono := hm
  z := z
  first := rfl
  last := rfl
  f i := linearPiece (t i) (t (i+1)) (z i) (y i)
  f' i _ := linearSpeed (t i) (t (i+1)) (z i) (y i)
  V := V
  J := J
  step i hi := by
    refine ⟨by simp [linearPiece],?_,linear_deriv (hv i hi),?_⟩
    · unfold linearPiece
      fun_prop
    rw [linear_end (hv i hi)]
    exact hj i hi

end Critical.Cap
