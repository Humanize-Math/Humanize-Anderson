import PaperAlignment.WavePrice

/-! Bounds in units of exp(b N), before the wave sum. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 250000


namespace Growth

def mass (n : ℕ) := ∑ i ∈ Finset.range n, |(-1:ℝ)^i * (n.choose (i+1):ℝ)|

variable {p : Data} {x : ℝ}

theorem node (hx : 2 ≤ x) (hA : p.m⁻¹ ≤ x) (hM : p.M ≤ x^2)
    (hC : p.C ≤ x^17) : nodePrice p ≤ x^29 := by
  have hx' : 1 ≤ x := by linarith
  have ht := p.mpos
  have h₀ : 0 ≤ p.A := (inv_pos.mpr ht).le
  have h₁ : 0 ≤ p.B := div_nonneg (sq_nonneg _) ht.le
  have ha : p.A ≤ x := hA
  have hb : p.B ≤ x^5 := by
    rw [Data.B,div_eq_mul_inv]
    exact (mul_le_mul (pow_le_pow_left₀ p.Mpos.le hM 2) hA
      (inv_pos.mpr ht).le (sq_nonneg _)).trans_eq (by ring)
  apply max_le
  · have hh : p.A^2*p.B ≤ x^7 :=
      (mul_le_mul (pow_le_pow_left₀ h₀ ha 2) hb h₁ (sq_nonneg _)).trans_eq (by ring)
    calc
      _ ≤ x^7+x^7 := add_le_add (ha.trans (le_self_pow₀ hx' (by decide : (7:ℕ) ≠ 0))) hh
      _ = 2*x^7 := (two_mul _).symm
      _ ≤ x*x^7 := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = x^8 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx' (by decide)
  · calc
      _ ≤ x^2*(x^5)^2*x^17 :=
        mul_le_mul (mul_le_mul (pow_le_pow_left₀ h₀ ha 2) (pow_le_pow_left₀ h₁ hb 2)
          (sq_nonneg _) (sq_nonneg _)) hC p.Cpos (by positivity)
      _ = _ := by ring

theorem pair (hx : 2 ≤ x) (hp : nodePrice p ≤ x^29)
    (hm : mass p.n ≤ x) {u v : UnitTorusL2} (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2) :
    price p u v ≤ x^32 := by
  have h₀ : 0 ≤ x := by linarith
  have hn : 0 ≤ nodePrice p := le_trans
    (mul_nonneg (by positivity : 0 ≤ p.A^2*p.B^2) p.Cpos) (le_max_right _ _)
  unfold price
  rw [← Finset.sum_mul]
  have h := mul_le_mul hp (hv.trans hx) (norm_nonneg _) (by positivity)
  have h' := mul_le_mul (hu.trans hx) h (mul_nonneg hn (norm_nonneg _)) h₀
  exact (mul_le_mul hm h' (mul_nonneg (norm_nonneg _)
    (mul_nonneg hn (norm_nonneg _))) h₀).trans_eq (by ring)

end Growth
end Critical.Waves
