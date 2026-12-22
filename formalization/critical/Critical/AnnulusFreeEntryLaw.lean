import Critical.AnnulusPointDiagonal
import Critical.StayStationary
import Critical.AlarmConjugate

noncomputable section
namespace Critical.Tangent.Reading
open PAM4D FixedMass MeasureTheory Modes Filter Topology TwoLoop.Physical
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance whirlEntryLawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1
local notation "charFn" => torusOperatorModeFn 1

variable {T : UnitTorusOperator}

private theorem off (ht : ∀ z f, T (torusTranslationIsometry z f) = torusTranslationIsometry z (T f))
    (i j : I) (hij : i ≠ j) : ⟪e i,T (e j)⟫_ℂ = 0 := by
  have hn : ∃ z : UnitTorus, charFn i z ≠ charFn j z := by
    by_contra! hh
    apply hij
    apply (torusOperatorMode_orthonormal 1).linearIndependent.injective
    apply Lp.ext
    filter_upwards [torusOperatorMode_coe (L := 1) i,torusOperatorMode_coe (L := 1) j]
      with z hi hj
    rw [hi,hj,hh]
  obtain ⟨z,hz⟩ := hn
  have hh := congrArg (fun u => (torusOperatorFourierBasis 1).repr u i) (ht z (e j))
  have hs : torusTranslationIsometry z (e j) = conj (charFn j z) • e j := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext l
    rw [Stay.repr_shift,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
    by_cases hl : l = j
    · rw [hl]
    · rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
        (torusOperatorMode_orthonormal 1).inner_eq_zero hl,mul_zero,mul_zero]
  dsimp only at hh
  rw [hs,Stay.repr_shift,map_smul,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply] at hh
  rw [mul_comm (⟪e i,T (e j)⟫_ℂ)] at hh
  exact (mul_eq_mul_right_iff.mp hh).resolve_left (fun h => hz
    (by simpa only [starRingEnd_self_apply] using congrArg conj h.symm))

theorem diagonalize_real
    (ht : ∀ z f, T (torusTranslationIsometry z f) = torusTranslationIsometry z (T f))
    (hs : ∀ f g, ⟪T f,g⟫_ℂ = ⟪f,T g⟫_ℂ)
    (hr : ∀ i, ⟪e (-i),T (e (-i))⟫_ℂ = ⟪e i,T (e i)⟫_ℂ) :
    T = projected T := by
  have he (i : I) : T (e i) = (raw T i : ℂ) • e i := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
      HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
    by_cases hk : k = i
    · subst k
      have hc : conj ⟪e i,T (e i)⟫_ℂ = ⟪e i,T (e i)⟫_ℂ := by rw [inner_conj_symm,hs]
      have hn := hr i
      rw [inner_self_eq_norm_sq_to_K,(torusOperatorMode_orthonormal 1).norm_eq_one i,RCLike.ofReal_one,one_pow,mul_one]
      change _ = ((((⟪e i,T (e i)⟫_ℂ).re+(⟪e (-i),T (e (-i))⟫_ℂ).re)/2:ℝ):ℂ)
      rw [hn,add_self_div_two,Complex.re_eq_add_conj,hc]
      ring
    · rw [off ht k i hk,(torusOperatorMode_orthonormal 1).inner_eq_zero hk,mul_zero]
  ext f : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext i
  rw [projected,torusFourierMultiplier_repr,HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    torusOperatorFourierBasis_apply,← hs,he,inner_smul_left,Complex.conj_ofReal]

end Critical.Tangent.Reading
