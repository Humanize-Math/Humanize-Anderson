import Critical.Nuclear
import Critical.ShiftGap

/-! §13. Remove damping only on a finite spectral interval in trace
norm. The exterior interval is estimated in operator norm. -/
noncomputable section
namespace Critical.ShortTest
open FixedMass PAM4D MeasureTheory Finset
open scoped InnerProductSpace FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

theorem finite_diagonal (v : SpectralBasis) (T : UnitTorusOperator) (z : ℕ → ℂ)
    (J : Finset ℕ) {δ : ℝ} (hd : 0 ≤ δ)
    (diag : ∀ i, T (v i) = z i • v i)
    (omit_bound : ∀ i ∉ J, ‖z i‖ ≤ δ) :
    NuclearTail T (∑ i ∈ J, ‖z i‖) δ := by
  let R (i : ℕ) := rank (z i • v i) (v i)
  let A := ∑ i ∈ J, R i
  have ha : NuclearTail A (∑ i ∈ J, ‖z i‖) 0 :=
    NuclearTail.sum J R _ fun i _ => by
      simpa only [norm_smul,v.orthonormal.norm_eq_one,mul_one] using rank_tail (z i • v i) (v i)
  have he (i j : ℕ) : R i (v j) = if i = j then z j • v j else 0 := by
    change ⟪v i,v j⟫_ℂ • (z i • v i) = _
    by_cases h : i = j
    · subst j
      simp [inner_self_eq_norm_sq_to_K,v.orthonormal.norm_eq_one]
    · rw [if_neg h,v.orthonormal.inner_eq_zero h,zero_smul]
  have hs : ‖T-A‖ ≤ δ := by
    refine SpectralModel.norm_of_diagonal v _ (fun j => if j ∈ J then 0 else z j)
      hd ?_ (fun j => ?_)
    · intro j
      rw [ContinuousLinearMap.sub_apply,diag,show A = ∑ i ∈ J, R i from rfl,
        ContinuousLinearMap.sum_apply]
      simp_rw [he]
      by_cases hj : j ∈ J <;> simp [hj]
    · by_cases hj : j ∈ J
      · simpa [hj] using hd
      · simpa [hj] using omit_bound j hj
  simpa only [zero_add,add_zero,sub_add_cancel] using (NuclearTail.negligible hs).add ha

private def changeCoeff (e σ : ℝ) : ℂ :=
  (e:ℂ)⁻¹ - ((e:ℂ) - Complex.I*(σ:ℂ))⁻¹

private theorem change_bound {e σ : ℝ} (he : e ≠ 0) (hs : 0 ≤ σ) :
    ‖changeCoeff e σ‖ ≤ σ / e^2 := by
  let z := (e:ℂ) - Complex.I*(σ:ℂ)
  have hz : |e| ≤ ‖z‖ := by simpa [z] using Complex.abs_re_le_norm z
  have hp := abs_pos.mpr he
  have hne := norm_pos_iff.mp (hp.trans_le hz)
  have h : changeCoeff e σ = -(Complex.I*(σ:ℂ)) / ((e:ℂ)*z) := by
    have hc : (e:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he
    change (e:ℂ)⁻¹-z⁻¹ = _
    field_simp
    unfold z
    ring
  rw [h,norm_div,norm_neg,norm_mul,Complex.norm_I,one_mul,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg hs,Complex.norm_real,Real.norm_eq_abs]
  exact div_le_div_of_nonneg_left hs (sq_pos_of_ne_zero he) (by
    rw [← sq_abs e,sq]
    exact mul_le_mul_of_nonneg_left hz hp.le)

/-- The low block needs an estimate only for the sum of inverse squares.
The spectral set is finite and may be chosen separately for each sample. -/
structure Damping (A R : UnitTorusOperator) (D δ : ℝ) where
  v : SpectralBasis
  e : ℕ → ℝ
  J : Finset ℕ
  σ : ℝ
  H : ℝ
  positive : 0 ≤ σ
  gap : ∀ i, e i ≠ 0
  real : ∀ i, A (v i) = (e i:ℂ)⁻¹ • v i
  damped : ∀ i, R (v i) = ((e i:ℂ) - Complex.I*(σ:ℂ))⁻¹ • v i
  high : 0 < H
  outside : ∀ i ∉ J, H ≤ |e i|
  small : σ/H^2 ≤ δ
  trace : σ * (∑ i ∈ J, (e i^2)⁻¹) ≤ D

theorem Damping.tail {A R : UnitTorusOperator} {D δ : ℝ}
    (p : Damping A R D δ) : NuclearTail (A-R) D δ := by
  have hd := p.high
  have hs := p.positive
  refine (finite_diagonal p.v (A-R) (fun i => changeCoeff (p.e i) p.σ) p.J
    (le_trans (by positivity) p.small) ?_ ?_).mono ?_ le_rfl
  · intro i
    rw [ContinuousLinearMap.sub_apply,p.real,p.damped,← sub_smul]
    rfl
  · intro i hi
    refine (change_bound (p.gap i) hs).trans ((div_le_div_of_nonneg_left hs
      (sq_pos_of_pos hd) ?_).trans p.small)
    simpa using pow_le_pow_left₀ hd.le (p.outside i hi) 2
  · apply le_trans _ p.trace
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [← div_eq_mul_inv]
      exact change_bound (p.gap i) hs

/-- Adding the smoothing correction L between two damped inverses. -/
theorem screen_tail {T S : RealAxis.Hamiltonian} {R U L : UnitTorusOperator}
    {D : ℝ} (h : ∀ f : UnitTorusDomain, S f = T f + L f)
    (hr : IsDomainInverse T R) (hu : IsDomainInverse S U)
    (hl : NuclearTail L D 0) : NuclearTail (R-U) (‖R‖*D*‖U‖) 0 := by
  have hid : R-U = R*L*U := by
    ext x : 1
    have he := hu.apply_inverse x
    rw [h] at he
    have hh := congrArg R he
    rw [map_add,hr.inverse_apply] at hh
    change U x + R (L (U x)) = R x at hh
    change R x - U x = R (L (U x))
    rw [← hh]
    abel
  rw [hid]
  exact hl.sandwich R U

end Critical.ShortTest
