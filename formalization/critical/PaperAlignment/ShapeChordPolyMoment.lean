import PaperAlignment.ShapeChordPolyField
import PaperAlignment.ShapeChordPolyCenter

/-! Exact simultaneous interpolation of the scaled diagonal mean and
the centered variance on a single probability space. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges.Six
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 600000

open scoped FixedMass InnerProductSpace
local instance chordPolyMomentOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
open TwoLoop.Return TwoLoop.Return.FinitePart.Mixing Trajectory.FirstContact.Outer
open Critical.Shape (sample_segment shapeNoise)
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {Q : KineticMatrix} (hQ : matrixCube Q (1/8)) (τ g c a : ℝ)
local notation "μ" => (P : Measure Ω)
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
local notation "K" => Alarm.Mass.green (matrixHeat Q hQ) τ


def mass (t : ℝ) :=
  shapeMass (along φ ψ t) W i hQ τ g (c+t*a)

def variance (t : ℝ) :=
  shapeVariance (along φ ψ t) W i hQ τ g (c+t*a)

theorem measured (ht : 0 < τ) (t : ℝ) :
    Integrable (full φ ψ W i hQ τ g c a t) μ ∧
    Integrable (fun z => ‖Trajectory.centeredRead P (full φ ψ W i hQ τ g c a t) z‖^2) μ := by
  let m := along φ ψ t
  let X := full φ ψ W i hQ τ g c a t
  have hh := raw_dominated m W i hQ ht g (g^2) (c+t*a)
  have hi : Integrable X μ := hh.int
  let b := ∫ z, X z ∂μ
  have hm := (hh.second.const_mul 2).add (integrable_const (2*‖b‖^2))
  refine ⟨hi,hm.mono' ((hi.sub (integrable_const b)).norm.aestronglyMeasurable.pow 2) ?_⟩
  filter_upwards with z
  have hd : ‖X z‖ ≤ returnEnvelope m W i Q τ g (g^2) (c+t*a) 0 z :=
    le_of_tendsto' (hh.limit z).norm fun s => hh.bound s z
  change ‖‖X z-b‖^2‖ ≤ 2*(returnEnvelope m W i Q τ g (g^2) (c+t*a) 0 z)^2+2*‖b‖^2
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (X z) b) 2).trans ?_
  linarith only [sq_nonneg (‖X z‖-‖b‖),pow_le_pow_left₀ (norm_nonneg _) hd 2]

theorem mass_eval (u : Fin 4 → ℂ) (t : ℝ) :
    τ*(eval u t).re = ∑ j, weight t j * (τ*(eval u (point j)).re) := by
  simp only [eval,Complex.re_sum,Complex.re_ofReal_mul,Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun k (i : Fin 4) => weight t k *
    (τ*(point k^i.val*(u i).re)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh := congrArg (· * (τ*(u i).re)) (monomial t ⟨i.val,by omega⟩)
  simp only [Finset.sum_mul] at hh
  refine Eq.trans (by ring) (Eq.trans hh.symm ?_)
  exact Finset.sum_congr rfl fun k _ => by ring

theorem interpolate (ht : 0 < τ) {t : ℝ} (hs : t ∈ Icc (0:ℝ) 1) :
    mass φ ψ W i hQ τ g c a t =
      ∑ j, weight t j * mass φ ψ W i hQ τ g c a (point j) ∧
    variance φ ψ W i hQ τ g c a t =
      ∑ j, weight t j * variance φ ψ W i hQ τ g c a (point j) := by
  have he := fun t (ht : t ∈ Icc (0:ℝ) 1) => coupled φ ψ W i hQ τ g c a ht
  have hi := fun t (_ : t ∈ Icc (0:ℝ) 1) => (measured φ ψ W i hQ τ g c a ht t).1
  refine ⟨?_,poly_square he hi (fun t _ => (measured φ ψ W i hQ τ g c a ht t).2) hs⟩
  let u := fun k => ∫ z, series φ ψ W i hQ τ g c a z k ∂μ
  have hv : ∀ t ∈ Icc (0:ℝ) 1, mass φ ψ W i hQ τ g c a t = τ*(eval u t).re :=
    fun t hh => congrArg (fun z : ℂ => τ*z.re) (poly_mean he hi hh)
  rw [hv t hs,mass_eval]
  exact Finset.sum_congr rfl fun j _ => by rw [hv _ (point_range j)]

end Critical.Shield.Method.Vary.ShapeGauges.Six
end