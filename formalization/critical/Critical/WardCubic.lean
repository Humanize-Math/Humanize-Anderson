import Critical.WardFifteen
import Critical.WardGram
import Critical.LoopPairs

/-! A uniform second-moment bound for the actual cubic return
on the torus. Neither the number nor the shape of the retained
frequencies enters the bound. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance WardCubicFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance WardCubicProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 146000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ : ℝ} {p : TwoLoop.Endpoint}
open Ward

def triple (p : I × I) (x : Ω) :=
  ξ φ W i (-p.1) x * ξ φ W i (p.1-p.2) x * ξ φ W i p.2 x

def cubicWeight (Q : KineticMatrix) (τ : ℝ) (p : I × I) :=
  greenAt Q τ p.1 * greenAt Q τ p.2

def cubicSum (Q : KineticMatrix) (τ : ℝ) (s : Finset I) :=
  Wick.series (s ×ˢ s) (cubicWeight Q τ) (triple φ W i)

namespace Wick
local notation "Y" => (I × I) × (I × I)

theorem triple_gram (p : Y) :
    gram (triple φ W i) p = fun x =>
      ξ φ W i (a p) x * ξ φ W i (b p) x * ξ φ W i (c p) x *
      ξ φ W i (d p) x * ξ φ W i (e p) x * ξ φ W i (f p) x := by
  ext x : 1
  simp only [gram,triple,map_mul,ξ_conj,neg_neg,neg_sub,a,b,c,d,e,f,mul_assoc]

theorem triple_integrable (p : Y) : Integrable (gram (triple φ W i) p) μ := by
  rw [triple_gram]
  exact sixth_integrable φ W i _ _ _ _ _ _

theorem triple_cost (hs : Summable (covariance φ i.ε)) (s : Finset Y) :
    Cost s (kernel (triple φ W i) μ) (15*(∑' k, covariance φ i.ε k)^2) := by
  have he : kernel (triple φ W i) μ =
      (fun p => wick6 φ W i (a p) (b p) (c p) (d p) (e p) (f p)) := by
    funext p
    rw [kernel,triple_gram]
    exact sixth φ W i _ _ _ _ _ _
  rw [he]
  exact sixth_cost φ W i hs s

end Wick

theorem cubic_bound (ht : 0 < τ) (hQ : matrixCube Q (1/8))
    (hs : Summable (covariance φ i.ε)) (s : Finset I) :
    Integrable (fun x => ‖cubicSum φ W i Q τ s x‖^2) μ ∧
    (∫ x, ‖cubicSum φ W i Q τ s x‖^2 ∂μ) ≤
      15*τ^4*(∑' k, covariance φ i.ε k)^2 := by
  have hg (j : I) : |greenAt Q τ j| ≤ τ := by
    have hh : 0 < matrixSymbol Q j := (matrixHeat Q hQ).pos j
    rw [greenAt,abs_of_pos (cutoffGreenSymbol_pos ht hh)]
    exact cutoffGreenSymbol_le_time hh
  have hw (p : I × I) : |cubicWeight Q τ p| ≤ τ^2 := by
    rw [cubicWeight,abs_mul,sq]
    exact mul_le_mul (hg _) (hg _) (abs_nonneg _) ht.le
  have hi := Wick.triple_integrable φ W i
  exact ⟨(Wick.gram_int (s ×ˢ s) (cubicWeight Q τ) _ hi).1,
    (Wick.gram_bound (s ×ˢ s) _ _ hi hw (Wick.triple_cost φ W i hs _)).trans_eq (by ring)⟩

end Critical.Trajectory.FirstContact.Outer
