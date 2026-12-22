import Critical.OriginBeamRoom
import Critical.WardCrude

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 350000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

variable {Q : KineticMatrix} {τ g q c : ℝ}
open Ward
open Wick


theorem beam_quadratic (ht : 0 < τ) (hQ : matrixCube Q (1/8))
    (hf : Summable (covariance φ i.ε)) (s : Finset (Fin 4 → ℤ)) :
    squareSumAt φ W i Q τ s ≤ 2*τ^2*(∑' j, covariance φ i.ε j) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hf.sum_le_tsum s (fun k _ => covariance_nn _ _ _)) (by positivity))
  rw [squareSumAt,Finset.sum_product,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hi := covariance_nn φ i.ε k
  have hx : covariance φ i.ε k ≤ 1 := (spectrum_range _ _).2
  have ha := mul_le_mul_of_nonneg_left hx hi
  have hb : ∀ l : Fin 4 → ℤ, (∑ j ∈ s, if l=j then (1:ℝ) else 0) ≤ 1 := by
    intro l
    simp only [Finset.sum_ite_eq]
    split <;> norm_num
  have he (j : Fin 4 → ℤ) := (symbol_limits ht hQ j)
  refine (Finset.sum_le_sum (s := s) (g := fun j =>
    τ^2*(covariance φ i.ε k)*((if k=j then (1:ℝ) else 0)+(if -k=j then 1 else 0)))
    (fun j _ => ?_)).trans ?_
  · rw [cubicWeight,two_contractions,← mul_assoc]
    have hu : greenAt Q τ k*greenAt Q τ j ≤ τ^2 := by
      rw [sq]; exact mul_le_mul (he k).2 (he j).2 (he j).1.le ht.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hu (by simpa only [sq,mul_one] using ha) (sq_nonneg _) (sq_nonneg _))
      (by split_ifs <;> norm_num)
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add (hb k) (hb (-k))) (by positivity)).trans_eq (by ring)

def beamWick (q τ c M : ℝ) :=
  q * (2*q^2*(15*τ^4*M^2)+2*(4*(τ*(c-1))^2)) + q^2*(2*τ^2*M)

theorem beam_gram (ht : 0 < τ) (hQ : matrixCube Q (1/8))
    (hf : Summable (covariance φ i.ε)) (s : Finset (Fin 4 → ℤ)) :
    let F x := cubicApprox φ W i Q τ g (g^2) c s x - (g:ℂ)*ξ φ W i 0 x
    Integrable (fun z => ‖F z‖^2) μ ∧
    (∫ z, ‖F z‖^2 ∂μ) ≤ beamWick (g^2) τ c (∑' j, covariance φ i.ε j) := by
  intro F
  let r := -2*greenAt Q τ 0*(c-1)
  have ha := unit_corr φ W i
  have hb := second_moment (Q := Q) (τ := τ) φ W i s
  obtain ⟨hi,hc⟩ := cubic_bound φ W i ht hQ hf s
  obtain ⟨E,_,he,hh⟩ := (Corr.of_diag hi rfl).square_bound ha
    (unit_cubic φ W i s).flip (g^2) r
  have hz := ((cubic_quadratic (Q := Q) (τ := τ) φ W i s).flip.combine
    (unit_quadratic φ W i s).flip (g^2) r).flip
  have hv := hh.square hb hz g (g^2)
  have h₀ : F = linearPair g (g^2) (cubicTail φ W i Q τ (g^2) c s)
      (quadraticSum φ W i Q τ s) := by
    ext1 x
    simp only [F,cubicApprox,centeredCubic,linearPair,cubicTail,Complex.ofReal_one]
    ring
  rw [h₀]
  refine ⟨hv.int_sq,?_⟩
  unfold r at hv
  rw [cubicTail,hv.diag,mul_zero,mul_zero,add_zero,mul_zero,add_zero]
  unfold beamWick
  rw [mul_one] at he
  exact add_le_add (mul_le_mul_of_nonneg_left (he.trans (add_le_add
    (mul_le_mul_of_nonneg_left hc (by positivity))
    (mul_le_mul_of_nonneg_left (scalar_square ht hQ c) (by norm_num)))) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (beam_quadratic φ W i ht hQ hf s) (sq_nonneg _))

end Critical.Trajectory.FirstContact.Outer

