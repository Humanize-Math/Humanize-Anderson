import Critical.OuterScales
import Critical.StayOuter

/-!
# Power counting in the outer residual

The same loss x absorbs the logarithm for every cutoff in a clock
corridor. Both commutators allow its square, as do the quadratic
corrector and the remaining product.
-/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Setup
open Filter FixedMass

variable {Ω : Type*} (a : Setup Ω)

def x : ℝ := a.g^(-1/8:ℝ)
def t : ℝ := a.i.ε * Real.sqrt a.i.length + a.i.ε^2*a.i.length

structure Small : Prop where
  length : 1 ≤ a.i.length
  unit : a.g ≤ 1
  lower : (a.g^2)⁻¹ ≤ a.i.length
  log : 1+Real.log a.i.length ≤ a.x
  radius : a.t^2 ≤ a.g^6
  cutoff : a.i.ε^4 ≤ a.g^6

theorem small :
    ∀ᶠ N : ℝ in atTop, ∀ {Ω : Type*} (a : Setup Ω), Record.Corridor N a.i → a.Small := by
  filter_upwards [scales] with N h
  intro Ω a ha
  obtain ⟨hl,hu,hn,hx,ht,hε⟩ := h a.i ha
  exact ⟨hl,hu,hn,hx,ht,hε⟩

namespace Small
variable {a} (h : a.Small)
include h

theorem one_le : 1 ≤ a.x := (le_add_of_nonneg_right (Real.log_nonneg h.length)).trans h.log

theorem positive : 0 < a.x := zero_lt_one.trans_le h.one_le

private theorem weighted (n : ℕ) {y : ℝ} (hy : y ≤ (n:ℝ)-1/4) :
    a.g^n * a.x^2 ≤ a.g^y := by
  rw [x,← Real.rpow_natCast a.g n,← Real.rpow_mul_natCast a.positive.le,
    ← Real.rpow_add a.positive]
  exact Real.rpow_le_rpow_of_exponent_ge a.positive h.unit (by push_cast; linarith only [hy])

theorem corrector : a.g^2*a.x^2 ≤ a.g^(7/4:ℝ) :=
  h.weighted 2 (by norm_num)

theorem product : a.g^6*a.x^2 ≤ a.g^(43/8:ℝ) :=
  h.weighted 6 (by norm_num)

theorem comm : a.g^2*a.t^2*a.x^2 ≤ a.g^(43/8:ℝ) := by
  have hh : a.g^2*a.t^2 ≤ a.g^6 :=
    (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ a.positive.le h.unit)).trans h.radius
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans h.product

theorem free : a.i.ε^4 ≤ a.g^(43/8:ℝ) := by
  refine h.cutoff.trans ?_
  rw [← Real.rpow_natCast a.g 6]
  exact Real.rpow_le_rpow_of_exponent_ge a.positive h.unit (by norm_num)

theorem heat : a.g^2*(a.x/a.i.length^2) ≤ a.g^(43/8:ℝ) := by
  have hi : a.i.length⁻¹ ≤ a.g^2 := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (sq_pos_of_pos a.positive)) h.lower
  have hx : a.x ≤ a.x^2 := by rw [sq]; exact le_mul_of_one_le_left h.positive.le h.one_le
  calc
    _ = a.g^2*(a.i.length⁻¹)^2*a.x := by rw [inv_pow]; ring
    _ ≤ a.g^2*(a.g^2)^2*a.x^2 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (inv_nonneg.mpr a.i.length_pos.le) hi _) (sq_nonneg _)) hx h.positive.le (by positivity)
    _ = a.g^6*a.x^2 := by ring
    _ ≤ _ := h.product

end Small
end Critical.Trajectory.FirstContact.Outer.Setup
