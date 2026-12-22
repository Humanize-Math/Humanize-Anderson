import Critical.SeedMesh

/-! The size of one local kernel is fixed before counting the cells.
Four powers suffice to cover the four-dimensional enlargement. -/
noncomputable section
namespace Critical.Seed

structure Plan (β : ℝ) where
  beta : 0 < β
  short : β ≤ 1
  δ : ℝ
  pos : 0 < δ
  small : 10*δ ≤ 1/8
  g : ℝ
  ratio : 0 < g
  step : g ≤ 10*δ/2
  M : ℝ
  amp : 24 ≤ M
  K : ℝ
  p : ℝ
  R : ℝ
  kernel : 0 < K
  spread : 0 < R

namespace Plan
variable {β : ℝ} (q : Plan β)

def A (N t : ℝ) : ℝ := q.K*N^q.p*t⁻¹

theorem A_pos {N t : ℝ} (hN : 1 ≤ N) (ht : 0 < t) : 0 < q.A N t := by
  have hn := zero_lt_one.trans_le hN
  have hk := q.kernel
  unfold A
  positivity

private def base : ℝ :=
  q.K*((2*q.R+1)^4 * (2+2*ScreenCount.traceConstant/(5*q.δ)) + 1)

def setup : Setup β where
  beta := q.beta
  short := q.short
  δ := q.δ
  pos := q.pos
  small := q.small
  g := q.g
  ratio := q.ratio
  step := q.step
  M := q.M
  amp := q.amp
  loss := {
    K := max q.base (max 1 (1+6/Real.log (1+q.g)))
    p := q.p+4
    pos := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_right _ _)) }
  capacity := (le_max_right _ _).trans (le_max_right _ _)

theorem price {N t : ℝ} (hN : 1 ≤ N) (ht : 0 < t) :
    q.A N t * ((2*(q.R*N)+1)^4 * (2+2*ScreenCount.traceConstant/(5*q.δ)) + 1) ≤
      q.setup.loss.factor N*t⁻¹ := by
  let C := 2+2*ScreenCount.traceConstant/(5*q.δ)
  have hn := zero_lt_one.trans_le hN
  have hR := q.spread
  have hp := q.pos
  have hc := ScreenCount.traceConstant_nonneg
  have hC : 0 ≤ C := by unfold C; positivity
  have hh : 2*(q.R*N)+1 ≤ (2*q.R+1)*N := by linarith only [hN]
  have hb : (2*(q.R*N)+1)^4*C+1 ≤ ((2*q.R+1)^4*C+1)*N^4 := by
    calc
      _ ≤ ((2*q.R+1)*N)^4*C+N^4 := add_le_add (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hh 4) hC) (one_le_pow₀ hN)
      _ = _ := by ring
  calc
    _ ≤ q.A N t * (((2*q.R+1)^4*C+1)*N^4) :=
      mul_le_mul_of_nonneg_left hb (q.A_pos hN ht).le
    _ = q.base * N^(q.p+4) * t⁻¹ := by
      rw [Real.rpow_add hn, show N^(4:ℝ) = N^4 by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast N 4]
      unfold A base C
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show q.base ≤ q.setup.loss.K from le_max_left _ _)
      (Real.rpow_nonneg hn.le (q.p+4))) (inv_nonneg.mpr ht.le)

end Plan

theorem total_fee {N t : ℝ} {n : ℕ} (ht : 0 < t) (hn : (n:ℝ)*t^2 ≤ 1) :
    (∑ _ : Fin n, t^2 * Real.exp (-N)) ≤ Real.exp (-N) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have h₀ : 0 ≤ (n:ℝ)*t^2 := mul_nonneg (Nat.cast_nonneg _) (sq_pos_of_pos ht).le
  simpa only [one_mul] using mul_le_mul hn le_rfl (Real.exp_pos (-N)).le (h₀.trans hn)

end Critical.Seed

