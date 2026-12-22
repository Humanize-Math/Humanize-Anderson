import Critical.ModeSelection
import Critical.Counting
noncomputable section
namespace Critical.Poles
open PAM4D FixedMass MeasureTheory Filter Topology ProbabilityTheory Resampling
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 960000

/-! A pole of a physical quadratic form. All vectors in a multiple
eigenspace contribute to its residue. The eigenvalue and radius may
depend on the residual noise. -/
variable {i : Cutoff} {r : FieldSample}
private def weight (b : Elliptic.Basis i r) (f : UnitTorusL2) (j : ℕ) :=
  ‖⟪b.u j,f⟫_ℂ‖^2

private theorem parseval (b : Elliptic.Basis i r) (f : UnitTorusL2) :
    HasSum (weight b f) (‖f‖^2) := by
  have hh := (b.u.hasSum_inner_mul_inner f f).mapL Complex.reCLM
  have he : ⟪f,f⟫_ℂ = (↑‖f‖:ℂ)^2 := inner_self_eq_norm_sq_to_K f
  rw [he] at hh
  have h : HasSum (weight b f) (Complex.reCLM ((↑‖f‖:ℂ)^2)) := by
    refine hh.congr_fun ?_
    intro j
    rw [← inner_conj_symm, Complex.conj_mul']
    simp [weight,← Complex.ofReal_pow]
  simpa [← Complex.ofReal_pow] using h

private theorem diagonal (b : Elliptic.Basis i r) (f : UnitTorusL2) (c z : ℝ)
    (R : UnitTorusOperator)
    (hi : IsDomainInverse (fixedMassOperator 1 i.strength i.ε (c-1)
      (r + ContinuousMap.const UnitTorus (z : ℂ))) R) :
    HasSum (fun j => weight b f j * (b.t j + c - coupling i.strength i.ε*z)⁻¹)
       (⟪f,R f⟫_ℂ).re := by
  have h := ((innerSL ℂ f).hasSum (R.hasSum (b.u.hasSum_repr f))).mapL Complex.reCLM
  refine h.congr_fun ?_
  intro j
  change _ = (⟪f,R (b.u.repr f j • b.u j)⟫_ℂ).re
  rw [map_smul,b.diagonal hi,inner_smul_right,inner_smul_right,
    HilbertBasis.repr_apply_apply,← inner_conj_symm f (b.u j)]
  rw [mul_left_comm, Complex.mul_conj]
  rw [← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq, mul_comm]
  rfl

private theorem separation (b : Elliptic.Basis i r) (t : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ j, b.t j ≠ t → d ≤ |b.t j-t| := by
  obtain ⟨B,hB,h⟩ := Elliptic.eigenvalue_count b.u b.t i.strength i.ε r b.mem b.eig b.ordered
  obtain ⟨N,hN⟩ := exists_nat_gt (B * (1+ (1+|t|))^2)
  have aux (n : ℕ) : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ j < n, b.t j ≠ t → d ≤ |b.t j-t| := by
    induction n with
    | zero => exact ⟨1,one_pos,le_rfl,by simp⟩
    | succ n ih =>
      obtain ⟨d,hd,hu,hj⟩ := ih
      by_cases he : b.t n = t
      · refine ⟨d,hd,hu,fun j hj' hne => hj j ?_ hne⟩
        have : j ≠ n := fun h => hne (h ▸ he)
        omega
      refine ⟨min d |b.t n-t|,lt_min hd (abs_pos.mpr (sub_ne_zero.mpr he)),
        (min_le_left _ _).trans hu,?_⟩
      intro j hj' hne
      rcases (Nat.le_of_lt_succ hj').eq_or_lt with rfl|hlt
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hj j hlt hne)
  obtain ⟨d,hd,hu,hj⟩ := aux N
  refine ⟨d,hd,fun j hne => ?_⟩
  rcases lt_or_ge j N with hlt|hlt
  · exact hj j hlt hne
  by_contra! hsmall
  have hbound : |b.t j| ≤ 1+|t| := by linarith [abs_sub_abs_le_abs_sub (b.t j) t]
  have hle := (h j).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_left hbound 1) 2) hB.le)
  linarith only [hle,hN,show (N:ℝ) ≤ j by exact_mod_cast hlt]

theorem residue (b : Elliptic.Basis i r) (f : UnitTorusL2) (hf : f ≠ 0) (c : ℝ) :
    ∃ t a C : ℝ, 0 < a ∧
      ∀ᶠ (z : ℝ) in 𝓝 (t / coupling i.strength i.ε), ∀ R : UnitTorusOperator,
      IsDomainInverse (fixedMassOperator 1 i.strength i.ε (c-1)
        (r + ContinuousMap.const UnitTorus (z : ℂ))) R →
      |(⟪f,R f⟫_ℂ).re - a / (t - coupling i.strength i.ε*z)| ≤ C := by
  classical
  let g := coupling i.strength i.ε
  have hg : 0 < g := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have hw := parseval b f
  have hw0 (j : ℕ) : 0 ≤ weight b f j := sq_nonneg _
  obtain ⟨k,hk⟩ : ∃ k, 0 < weight b f k := by
    by_contra! h
    have hu : weight b f = 0 := funext fun j => le_antisymm (h j) (hw0 j)
    rw [hu] at hw
    exact (sq_pos_of_pos (norm_pos_iff.mpr hf)).ne' (hw.unique hasSum_zero)
  let t := b.t k + c
  let w (j : ℕ) := if b.t j = b.t k then weight b f j else 0
  have hp (j : ℕ) : 0 ≤ w j := by unfold w; split <;> simp [hw0]
  have hs : Summable w := .of_nonneg_of_le hp
    (by intro j; unfold w; split <;> simp [hw0]) hw.summable
  obtain ⟨d,hd,hgap⟩ := separation b (b.t k)
  refine ⟨t,∑' j, w j, ‖f‖^2 * (d/2)⁻¹,hs.tsum_pos hp k (by simpa [w] using hk),?_⟩
  have he : ∀ᶠ z : ℝ in 𝓝 (t/g), |t-g*z| < d/2 := by
    have hc : Continuous (fun z : ℝ => |t-g*z|) := by fun_prop
    apply hc.continuousAt.eventually (gt_mem_nhds _)
    simp only [mul_div_cancel₀ _ hg.ne',sub_self,abs_zero]
    positivity
  filter_upwards [he] with z hz
  intro R hi
  rw [div_eq_mul_inv]
  have hx := (diagonal b f c z R hi).sub (hs.hasSum.mul_right (t-g*z)⁻¹)
  have hb := hw.mul_right (d/2)⁻¹
  have hpoint (j : ℕ) :
      |weight b f j * (b.t j + c - g*z)⁻¹ - w j * (t-g*z)⁻¹| ≤
        weight b f j * (d/2)⁻¹ := by
    by_cases hj : b.t j = b.t k
    · rw [show w j = weight b f j by simp [w,hj], hj,show t = b.t k+c from rfl,sub_self,abs_zero]
      exact mul_nonneg (hw0 j) (by positivity)
    rw [show w j = 0 by simp [w,hj],zero_mul,sub_zero,abs_mul,abs_inv,abs_of_nonneg (hw0 j)]
    apply mul_le_mul_of_nonneg_left _ (hw0 j)
    have hl : d/2 ≤ |b.t j+c-g*z| := by
      have hh := abs_sub (b.t j + c - g*z) (t - g*z)
      rw [show b.t j+c-g*z-(t-g*z) = b.t j-b.t k by dsimp [t];ring] at hh
      linarith [hgap j hj]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hl
  exact abs_le.mpr ⟨hasSum_le (fun j => (abs_le.mp (hpoint j)).1) hb.neg hx,
    hasSum_le (fun j => (abs_le.mp (hpoint j)).2) hx hb⟩

end Critical.Poles
