import Critical.Fourier

/-! The real part of a kernel in physical space. In Fourier coordinates
conjugation reverses both frequencies. The projection preserves BL tests. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass ComplexConjugate

private theorem twoPos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

def reflectConj (x : Fourier) : Fourier :=
  ⟨fun k => conj (x (-k)), memℓp_gen (by
    simp only [Complex.norm_conj]
    exact (Equiv.neg Mode).summable_iff.mpr ((lp.memℓp x).summable twoPos))⟩

theorem reflectConj_apply (x : Fourier) (k : Mode) : reflectConj x k = conj (x (-k)) := rfl

theorem reflectConj_bound (x : Fourier) : ‖reflectConj x‖ ≤ ‖x‖ := by
  apply lp.norm_le_of_tsum_le twoPos (norm_nonneg _)
  rw [lp.norm_rpow_eq_tsum twoPos x]
  simp only [reflectConj_apply, Complex.norm_conj]
  exact ((Equiv.neg Mode).tsum_eq (fun k => ‖x k‖ ^ (2 : ℝ≥0∞).toReal)).le

def realPart (x : Fourier) : Fourier := (1 / 2 : ℝ) • (x + reflectConj x)

theorem realPart_apply (x : Fourier) (k : Mode) :
    realPart x k = (x k + conj (x (-k))) / 2 := by
  simp [realPart, lp.coeFn_smul, reflectConj_apply, Complex.real_smul, div_eq_mul_inv, mul_comm]
  ring

theorem realPart_fixed {x : Fourier} (hx : ∀ k : Mode, x (-k) = conj (x k)) :
    realPart x = x := by
  ext k
  rw [realPart_apply, hx, starRingEnd_self_apply]
  ring

theorem realPart_lipschitz : LipschitzWith 1 realPart := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h : reflectConj x - reflectConj y = reflectConj (x-y) := by
    ext k
    simp [lp.coeFn_sub,reflectConj_apply]
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, realPart, realPart,
    ← smul_sub, add_sub_add_comm, h, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [norm_add_le (x-y) (reflectConj (x-y)), reflectConj_bound (x-y)]

end Critical
