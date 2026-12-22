import Critical.RankOne

/-! Recover the spectral series of the physical inverse from eigenfunctions.
Neither a measurable spectral enumeration nor a limit in operator norm is used. -/
noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal InnerProductSpace FixedMass NNReal ComplexConjugate
namespace Critical.Elliptic
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

private def coord (k : Mode) : Fourier →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun x : Fourier => x k
       map_add' := by intros; rfl
       map_smul' := by intros; rfl } : Fourier →ₗ[ℝ] ℂ) 1
    (fun x => by
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) x k)

theorem diagonal_series (u : HilbertBasis ℕ ℂ UnitTorusL2) (R : UnitTorusOperator)
    (a : ℕ → ℝ) (hd : ∀ j, R (u j) = (a j : ℂ) • u j)
    (hs : Summable (fun j => ‖residue (u j)‖)) :
    HasSum (fun j => a j • residue (u j)) (to94 (kernel16 R)) := by
  have ha (j : ℕ) : ‖a j‖ ≤ ‖R‖ := by
    have hh := R.le_opNorm (u j)
    rw [hd j, norm_smul, Complex.norm_real, u.orthonormal.norm_eq_one, mul_one, mul_one] at hh
    exact hh
  have hx : Summable (fun j => a j • residue (u j)) := by
    apply Summable.of_norm_bounded _ (hs.mul_left ‖R‖)
    intro j
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (ha j) (norm_nonneg _)
  obtain ⟨x,hx⟩ := hx
  suffices he : x = to94 (kernel16 R) by exact he ▸ hx
  ext k
  have hv := (coord k).hasSum hx
  apply hv.unique
  have hh := (innerSL ℂ (torusOperatorMode 1 k.1)).hasSum
    (R.hasSum (u.hasSum_repr (torusOperatorMode 1 k.2)))
  change HasSum _ (to94 (kernel16 R) k)
  rw [kernel94_apply]
  apply HasSum.congr_fun (hh.mul_left (factor 94 k : ℂ))
  intro j
  symm
  change (factor 94 k : ℂ) * ⟪torusOperatorMode 1 k.1,
    R (u.repr (torusOperatorMode 1 k.2) j • u j)⟫_ℂ =
    a j • residue (u j) k
  rw [map_smul, hd, HilbertBasis.repr_apply_apply, inner_smul_right, inner_smul_right,
    residue, kernel94_apply, torusOperatorKernelCoeff, rank_apply, inner_smul_right, Complex.real_smul]
  ring

variable {i : Cutoff} {r : FieldSample}
structure Basis (i : Cutoff) (r : FieldSample) where
  u : HilbertBasis ℕ ℂ UnitTorusL2
  t : ℕ → ℝ
  ordered : Monotone (fun j => |t j|)
  mem : ∀ j, u j ∈ UnitTorusDomain
  eig : ∀ j, fixedMassOperator 1 i.strength i.ε (-1) r ⟨u j, mem j⟩ = (t j : ℂ) • u j

namespace Basis
variable (b : Basis i r)

theorem shift (c z : ℝ) (j : ℕ) :
    fixedMassOperator 1 i.strength i.ε (c-1) (r + ContinuousMap.const UnitTorus (z : ℂ))
        ⟨b.u j,b.mem j⟩ =
      ((b.t j + c - coupling i.strength i.ε * z : ℝ) : ℂ) • b.u j := by
  have he := b.eig j
  rw [fixedMassOperator_apply] at he
  rw [fixedMassOperator_add_constant_mode, LinearMap.sub_apply, LinearMap.smul_apply,
    Submodule.subtype_apply, fixedMassOperator_apply, Complex.ofReal_sub, Complex.ofReal_sub,
    Complex.ofReal_add]
  simp only [Complex.ofReal_one, Complex.ofReal_neg, add_smul, sub_smul, neg_smul, one_smul,
    sub_self, zero_smul, add_zero] at he ⊢
  rw [← he]
  abel

theorem diagonal {c z : ℝ} {R : UnitTorusOperator}
    (h : IsDomainInverse (fixedMassOperator 1 i.strength i.ε (c-1)
      (r + ContinuousMap.const UnitTorus (z : ℂ))) R) (j : ℕ) :
    R (b.u j) = (((b.t j+c-coupling i.strength i.ε*z)⁻¹ : ℝ):ℂ) • b.u j := by
  have he := h.inverse_apply ⟨b.u j,b.mem j⟩
  rw [b.shift, map_smul] at he
  let d : ℂ := ((b.t j+c-coupling i.strength i.ε*z:ℝ):ℂ)
  change d • R (b.u j) = b.u j at he
  have hn : d ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at he
    exact b.u.orthonormal.ne_zero j he.symm
  rw [Complex.ofReal_inv]
  exact (eq_inv_smul_iff₀ hn).mpr he

theorem expansion (hr : ∀ x, conj (r x) = r x) (hs : Summable (fun j => ‖residue (b.u j)‖))
    (c : ℝ) : ∀ᵐ z ∂gaussianReal 0 1, HasSum
      (fun j => (b.t j+c-coupling i.strength i.ε*z)⁻¹ • residue (b.u j))
      (to94 (shiftedKernel i c r z)) := by
  letI : NoAtoms (gaussianReal 0 1) := by
    rw [← uvNormalMeasure_eq_gaussian]
    exact normalMeasure_noAtoms
  have hp := fixedMassConstantPoles_countable 1 zero_lt_one i.strength i.ε (c-1) r hr
    (coupling_ne_zero_of_unit_cutoff i.coupling_pos i.positive i.small)
  have he : ∀ᵐ z : ℝ ∂gaussianReal 0 1, IsUnit (fixedMassFactor 1 zero_lt_one i.strength i.ε (c-1)
      (r + ContinuousMap.const UnitTorus (z:ℂ))) := hp.measure_zero _
  filter_upwards [he] with z hz
  exact diagonal_series b.u _ _ (b.diagonal (fixedMassInverseVersion_isDomainInverse
    1 zero_lt_one i.strength i.ε (c-1) _ hz)) hs

def Regular : Prop := ∃ C : ℝ, 0 < C ∧ ∀ j, ∃ v, Smoothed (b.u j) v ∧
  ‖v‖ ≤ C / (1 + |b.t j|)^4

def Count : Prop := ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, (j:ℝ)+1 ≤ B*(1+|b.t j|)^2

theorem series (hr : ∀ x, conj (r x) = r x) (hc : b.Count) (hs : b.Regular) :
    Nonempty (ResolventSeries i r) := by
  obtain ⟨B,hB,hb⟩ := hc
  obtain ⟨C,hC,hc⟩ := hs
  obtain ⟨D,hD,hd⟩ := uniform_residue
  have hbound (j : ℕ) : ‖residue (b.u j)‖ ≤ (D*C / (1+|b.t j|)^4)^2 := by
    obtain ⟨v,hv,hn⟩ := hc j
    rw [mul_div_assoc]
    exact (hd _ _ hv).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hn hD.le) 2)
  refine ⟨⟨b.t, fun j => residue (b.u j), B, D*C, hB, mul_pos hD hC, hb, hbound,
    b.expansion hr ?_⟩⟩
  have hp : Summable (fun j : ℕ => 1 / ((j:ℝ)+1)^2) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine (hp.mul_left ((D*C)^2*B^2)).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_
  apply (hbound j).trans
  have hh := pow_le_pow_left₀ (by positivity) (hb j) 2
  rw [mul_pow,← pow_mul] at hh
  rw [div_pow,← pow_mul,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by simp : 1 ≤ 1 + |b.t j|) (by decide : 2*2 ≤ 4*2))
    (sq_nonneg _))) (sq_nonneg _)
end Basis
end Critical.Elliptic
