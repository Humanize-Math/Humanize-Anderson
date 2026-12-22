import Critical.OriginSize

/-! Contribution of the cubic polynomial to the two scalar rows.
The mass and its variation are in units of the squared initial radius.
The dimensional derivative is taken with that radius fixed. -/
noncomputable section
namespace Critical.Tangent.Origin
open Filter Topology
set_option maxHeartbeats 370000

variable {N A L θ g t C H J ℓ M d w a : ℝ}

structure Terms where
  I : ℝ
  jetI : ℝ
  B : ℝ
  jetB : ℝ
  mass : ℝ
  zero : ℝ

namespace Terms
variable (p : Terms)
def drift (g a w : ℝ) := w*p.I + g^2*p.jetI - a
def linear (g : ℝ) := g^2*p.I - p.mass
def variance (g a w : ℝ) :=
  w + (2*g^2*w*p.B + (g^2)^2*p.jetB) +
    4*p.zero*(w*p.linear g + g^2*p.drift g a w)

structure Bounds (C t g ℓ d : ℝ) : Prop where
  large : 32 ≤ C
  room : C+2 ≤ t
  I : |p.I| ≤ (C/8)*ℓ^2
  jetI : |p.jetI| ≤ (C/8)*ℓ^2
  B : |p.B| ≤ t^4
  jetB : |p.jetB-d| ≤ (C/2)*(t^2)⁻¹
  mass : |p.mass| ≤ t^5*g^2
  zero : |p.zero| ≤ 1

variable {p} (h : p.Bounds C t g ℓ d) (hs : Small t g ℓ)
include hs

theorem err_mass :
    t^2*(g*ℓ^2)^4 ≤ g^2*(t^2)⁻¹ := by
  have hg := hs.positive
  have hl := zero_lt_one.trans_le hs.lower
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hs.upper 2) hg.le) 4)
      (sq_nonneg t)).trans ?_
  rw [show t^2*(g*(t^2)^2)^4 = g^2*(g^2*t^18) by ring]
  exact mul_le_mul_of_nonneg_left (hs.shrink (by decide : 18+2 ≤ 30)) (sq_nonneg _)

theorem err_cov :
    t^2*(g*ℓ^2)^5 ≤ (g^2)^2*(t^2)⁻¹ := by
  have hl := zero_lt_one.trans_le hs.lower
  have hg := hs.positive
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hs.upper 2) hg.le) 5)
      (sq_nonneg t)).trans ?_
  rw [show t^2*(g*(t^2)^2)^5 = (g^2)^2*(g*t^22) by ring]
  exact mul_le_mul_of_nonneg_left (hs.reduce (by decide : 22+2 ≤ 30)) (sq_nonneg _)

include h

theorem quadratic (hw : |w| ≤ (2+C)*(g^2)^2) :
    |w| ≤ t*(g^2)^2 ∧ |w| ≤ g^2 := by
  have r := hw.trans (mul_le_mul_of_nonneg_right
    (by linarith only [h.room] : 2+C ≤ t) (sq_nonneg _))
  have he : g^2*t ≤ 1 := by
    simpa only [pow_one,pow_zero,inv_one] using hs.shrink (by decide : 1+0 ≤ 30)
  refine ⟨r,r.trans ?_⟩
  rw [show t*(g^2)^2 = g^2*(g^2*t) by ring]
  exact mul_le_of_le_one_right (sq_nonneg _) he

theorem linear_size : |p.linear g| ≤ 2*t^5*g^2 := by
  have ht := zero_lt_one.trans_le hs.unit
  have hl := zero_lt_one.trans_le hs.lower
  have hi := h.I.trans (mul_le_mul (by linarith only [h.room,ht] : C/8 ≤ t)
    (pow_le_pow_left₀ hl.le hs.upper 2) (sq_nonneg _) ht.le)
  rw [show t*(t^2)^2 = t^5 by ring] at hi
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hi (sq_nonneg g)) h.mass).trans_eq (by ring)
end Terms

end Critical.Tangent.Origin
