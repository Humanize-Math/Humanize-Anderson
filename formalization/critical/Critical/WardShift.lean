import Critical.WardDiagonal

/-! Computing the expectation of the same polynomial at a
nonzero mode. The scalar correction has no frequency dependence. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance finiteShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Shield.Alarm.Mass
open Wick

def partialValue (Q : KineticMatrix) (τ g q c : ℝ) (l : I) (s : Finset I) (x : Ω) :=
  returnValue φ W i Q τ g q c l x (partialResponse φ W i Q τ l s x)

def staticValue (Q : KineticMatrix) (τ q c : ℝ) (l : I) (s : Finset I) :=
  q * (∑ j ∈ s, greenAt Q τ j * covariance φ i.ε (j-l)) - (c-1)

theorem shift_quadratic (l : I) (s : Finset I) (x : Ω) :
    series s (greenAt Q τ) (fun j => second φ W i (j-l)) x =
      return₂ φ W i l x (partialResponse φ W i Q τ l s x) -
      ↑(∑ j ∈ s, greenAt Q τ j * covariance φ i.ε (j-l)) := by
  unfold series second centeredPair
  rw [return₂_partial,Complex.ofReal_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [second_mean,diagonal_noise,Complex.ofReal_mul,mul_sub]

theorem partial_mean (g q c : ℝ) (l : I) (s : Finset I) :
    Integrable (partialValue φ W i Q τ g q c l s) μ ∧
    (∫ x, partialValue φ W i Q τ g q c l s x ∂μ) = (staticValue φ i Q τ q c l s : ℂ) := by
  have ha := centered_linear φ W i 0
  have hb := Wick.Centered.sum (fun j => centered_double φ W i (j-l)) s (greenAt Q τ)
  have hc := Wick.Centered.sum
    (fun p : I × I => centered_triple φ W i (p.1-l,p.2-l)) (s ×ˢ s) (cubicWeight Q τ)
  let A := (ha.combine hc (g-2*g*(c-1)*greenAt Q τ l) (g*q)).combine hb 1 q
  have eq : partialValue φ W i Q τ g q c l s =
      (fun x => linearPair 1 q
        (linearPair (g-2*g*(c-1)*greenAt Q τ l) (g*q) (ξ φ W i 0)
          (series (s ×ˢ s) (cubicWeight Q τ)
            (fun p => triple φ W i (p.1-l,p.2-l))))
        (series s (greenAt Q τ) (fun j => second φ W i (j-l))) x +
        (staticValue φ i Q τ q c l s : ℂ)) := by
    funext x
    unfold partialValue returnValue staticValue linearPair
    rw [shift_quadratic,return₃_partial]
    unfold series
    push_cast
    ring
  rw [eq]
  refine ⟨A.int.add (integrable_const _),?_⟩
  rw [integral_add A.int (integrable_const _),A.mean,integral_const]
  simp

end Critical.Trajectory.FirstContact.Outer
