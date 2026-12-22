import PaperAlignment.ShapeChordPolyRate
import PaperAlignment.ShapeBubbleOrigin

/-! The seven-point interpolation is exact for the lattice covariance,
which has degree four. It therefore agrees with the physical shape speed. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges.Six
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 600000

open TwoLoop.Return TwoLoop.Return.FinitePart
variable (φ ψ : UnitTorusMollifier)
variable {L ℓ t : ℝ} {Q : Entries}

theorem scalar (u : Fin 7 → ℝ) (t : ℝ) :
    (∑ i, t^i.val*u i) = ∑ k, weight t k * ∑ i, point k^i.val*u i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun k (i : Fin 7) => weight t k * (point k^i.val*u i))]
  simp only [← mul_assoc,← Finset.sum_mul,monomial]

theorem fourth (x y t : ℝ) : quartic x y t = blend (quartic x y) t := by
  let d := y-x
  let u : Fin 7 → ℝ := ![(x^4+x^2)/2,(4*x^3*d+2*x*d)/2,(6*x^2*d^2+d^2)/2,
    2*x*d^3,d^4/2,0,0]
  have he (v : ℝ) : quartic x y v = ∑ i, v^i.val*u i := by
    norm_num [Fin.sum_univ_succ,u,quartic,d]
    ring
  unfold blend
  simp_rw [he]
  exact scalar u t

theorem grid_value (ht : t ∈ Icc (0:ℝ) 1) (ε τ : ℝ) (M : KineticMatrix) (k : Grid 4) :
    lattice (Mixing.along φ ψ t) ε τ M k =
      ∑ i, weight t i * lattice (Mixing.along φ ψ (point i)) ε τ M k := by
  let p := ε • periodicFrequency 1 k
  have he (f : UnitTorusMollifier) : lattice f ε τ M k =
      4 * density f p * cutoffGreenSymbol τ (matrixSymbol M k)^2 := by
    unfold lattice covariance density p
    ring
  have hh (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      density (Mixing.along φ ψ s) p = quartic (transform φ p).re (transform ψ p).re s := by
    rw [Mixing.along_eq φ ψ hs,segment_density]
  simp only [he,hh _ ht,hh _ (point_range _)]
  rw [fourth _ _ t,blend,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem grid_rate
    (hs : ∀ t ∈ Icc (0:ℝ) 1, HasSum
      (lattice (Mixing.along φ ψ t) L⁻¹ ((L⁻¹*ℓ)^2) (Matrix.of Q))
      (Mixing.physical φ ψ L ℓ Q t))
    (ht : t ∈ Icc (0:ℝ) 1)
    (hd : HasDerivWithinAt (Mixing.physical φ ψ L ℓ Q)
      (Mixing.gridSpeed φ ψ L ℓ (Matrix.of Q) t) (Icc 0 1) t) :
    rate (Mixing.physical φ ψ L ℓ Q) t = Mixing.gridSpeed φ ψ L ℓ (Matrix.of Q) t := by
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0:ℝ) < 1) t ht
  refine Eq.trans (HasDerivWithinAt.derivWithin (within ?_ ht) hu).symm (hd.derivWithin hu)
  intro x hx
  refine (hs x hx).unique ?_
  exact (hasSum_sum (s := Finset.univ) fun j _ =>
    (hs _ (point_range j)).mul_left (weight x j)).congr_fun fun k => grid_value φ ψ hx _ _ _ k

end Critical.Shield.Method.Vary.ShapeGauges.Six
end