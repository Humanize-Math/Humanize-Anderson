import Critical.OriginBeamWick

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


def primary (g : ℝ) (z : Ω) : ℝ := ((g:ℂ)*ξ φ W i 0 z).re

theorem primary_eq (g : ℝ) (z : Ω) :
    (primary φ W i g z:ℂ) = (g:ℂ)*ξ φ W i 0 z := by
  let a := (g:ℂ)*ξ φ W i 0 z
  have he : conj a = a := by
    simp only [a,map_mul,Complex.conj_ofReal,ξ_conj,neg_zero]
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi
  exact Complex.ext rfl (show (0:ℝ) = a.im by linarith only [hi])

theorem primary_corr (g : ℝ) :
    Corr μ (fun z => (primary φ W i g z:ℂ)) (fun z => (primary φ W i g z:ℂ)) (g^2) := by
  simp_rw [primary_eq]
  have hh := unit_corr φ W i
  simpa only [mul_one,sq] using ((hh.scale g).flip.scale g)

theorem primary_int (g : ℝ) :
    Integrable (primary φ W i g) μ ∧ ∫ z, primary φ W i g z ∂μ = 0 := by
  have hh := centered_linear φ W i 0
  have hi : Integrable (primary φ W i g) μ := (hh.1.const_mul (g:ℂ)).re
  refine ⟨hi,?_⟩
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_zero]
  simp_rw [primary_eq]
  rw [integral_const_mul,hh.2,mul_zero]

theorem primary_square (g : ℝ) :
    Integrable (fun z => primary φ W i g z ^ 2) μ ∧
      (∫ z, primary φ W i g z ^ 2 ∂μ) = g^2 := by
  have h := primary_corr φ W i g
  simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using And.intro h.int_sq h.diag

open Trajectory (centeredRead)

theorem beam_limit (ht : 0 < τ) (hQ : matrixCube Q (1/8))
    (hf : Summable (covariance φ i.ε)) (g c : ℝ) :
    let F := centeredRead P (diagValue φ W i hQ τ g (g^2) c 0)
    (∫ z, ‖F z - (primary φ W i g z:ℂ)‖^2 ∂μ) ≤
      beamWick (g^2) τ c (∑' j, covariance φ i.ε j) := by
  intro F
  have hu := primary_corr φ W i g
  have hd := raw_dominated φ W i hQ ht g (g^2) c
  simp_rw [norm_sub_rev (F _)]
  refine le_of_tendsto' (hd.distance (primary_int φ W i g).1.ofReal hu.int_sq).2 ?_
  intro s
  change (∫ z, ‖(primary φ W i g z:ℂ) -
    (cubicRaw φ W i Q τ g (g^2) c s z-(∫ u, cubicRaw φ W i Q τ g (g^2) c s u ∂μ))‖^2 ∂μ) ≤ _
  simp_rw [raw_center,primary_eq,norm_sub_rev ((g:ℂ)*_)]
  exact (beam_gram φ W i ht hQ (g := g) (c := c) hf s).2

end Critical.Trajectory.FirstContact.Outer

