import Critical.TangentFourthGauge


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextAlgebraFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
variable {s t C M r : ℝ}

/-! Only the product in the observed covariance direction has to be
carried between scales.  These identities are multilinear expansions of
the source, before time integration and before taking absolute values. -/

abbrev Random (Ω : Type) := Ω → ℂ

def avg (X : Random Ω) := ∫ z, X z ∂μ

def pair (X Y : Random Ω) := avg μ (X*Y)-avg μ X * avg μ Y

def triple (X Y Z : Random Ω) :=
  avg μ (X*Y*Z) - avg μ (X*Y)*avg μ Z - avg μ (X*Z)*avg μ Y -
    avg μ (Y*Z)*avg μ X + 2*avg μ X * avg μ Y * avg μ Z

def fourth (X Y Z W : Random Ω) :=
  avg μ (X*Y*Z*W)
    - avg μ (X*Y*Z)*avg μ W - avg μ (X*Y*W)*avg μ Z
    - avg μ (X*Z*W)*avg μ Y - avg μ (Y*Z*W)*avg μ X
    - avg μ (X*Y)*avg μ (Z*W) - avg μ (X*Z)*avg μ (Y*W) - avg μ (X*W)*avg μ (Y*Z)
    + 2*(avg μ (X*Y)*avg μ Z*avg μ W+avg μ (X*Z)*avg μ Y*avg μ W+
        avg μ (X*W)*avg μ Y*avg μ Z+avg μ (Y*Z)*avg μ X*avg μ W+
        avg μ (Y*W)*avg μ X*avg μ Z+avg μ (Z*W)*avg μ X*avg μ Y)
    - 6*avg μ X*avg μ Y*avg μ Z*avg μ W

theorem pair_swap (X Y : Random Ω) : pair μ X Y = pair μ Y X := by
  rw [pair,pair,mul_comm X,mul_comm (avg μ X)]

theorem triple_swap (X Y Z : Random Ω) : triple μ X Y Z = triple μ Y X Z := by
  unfold triple
  rw [mul_comm X Y]
  ring

theorem triple_tail (X Y Z : Random Ω) : triple μ X Y Z = triple μ X Z Y := by
  unfold triple
  rw [mul_right_comm X Y Z,mul_comm Y Z]
  ring

theorem pair_product (X Y Z : Random Ω) :
    pair μ X (Y*Z) = triple μ X Y Z+pair μ X Y*avg μ Z+pair μ X Z*avg μ Y := by
  unfold pair triple
  rw [← mul_assoc X Y Z]
  ring

theorem triple_product (X Y Z W : Random Ω) :
    triple μ X Y (Z*W) = fourth μ X Y Z W + triple μ X Y Z*avg μ W +
      triple μ X Y W*avg μ Z + pair μ X Z*pair μ Y W + pair μ X W*pair μ Y Z := by
  unfold triple fourth pair
  rw [← mul_assoc (X*Y) Z W,← mul_assoc X Z W,← mul_assoc Y Z W]
  ring

structure Slot (Ω : Type) where
  value : Random Ω
  tangent : Random Ω

local notation "D" => Slot Ω

def d2 (X Y : D) := pair μ X.tangent Y.value+pair μ X.value Y.tangent

def d3 (X Y Z : D) :=
  triple μ X.tangent Y.value Z.value + triple μ X.value Y.tangent Z.value +
    triple μ X.value Y.value Z.tangent

def d4 (X Y Z W : D) :=
  fourth μ X.tangent Y.value Z.value W.value + fourth μ X.value Y.tangent Z.value W.value +
    fourth μ X.value Y.value Z.tangent W.value + fourth μ X.value Y.value Z.value W.tangent

def source2 (X Y Z : D) :=
  pair μ X.tangent (Y.value*Z.value) + pair μ X.value (Y.tangent*Z.value) +
    pair μ X.value (Y.value*Z.tangent)

def source3 (X Y Z W : D) :=
  triple μ X.tangent Y.value (Z.value*W.value) +
    triple μ X.value Y.tangent (Z.value*W.value) +
    triple μ X.value Y.value (Z.tangent*W.value) +
    triple μ X.value Y.value (Z.value*W.tangent)

theorem product2 (X Y Z : D) :
    source2 μ X Y Z = d3 μ X Y Z +
      d2 μ X Y*avg μ Z.value + pair μ X.value Y.value*avg μ Z.tangent +
      d2 μ X Z*avg μ Y.value + pair μ X.value Z.value*avg μ Y.tangent := by
  simp only [source2,pair_product,d2,d3]
  ring

theorem product3 (X Y Z W : D) :
    source3 μ X Y Z W = d4 μ X Y Z W +
      d3 μ X Y Z*avg μ W.value + triple μ X.value Y.value Z.value*avg μ W.tangent +
      d3 μ X Y W*avg μ Z.value + triple μ X.value Y.value W.value*avg μ Z.tangent +
      d2 μ X Z*pair μ Y.value W.value + pair μ X.value Z.value*d2 μ Y W +
      d2 μ X W*pair μ Y.value Z.value + pair μ X.value W.value*d2 μ Y Z := by
  simp only [source3,triple_product,d2,d3,d4]
  ring

end Critical.Tangent.Cubic
