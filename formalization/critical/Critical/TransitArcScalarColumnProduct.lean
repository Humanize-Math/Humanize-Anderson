import Critical.TransitArcScalarRings

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)

abbrev Column := ℂ × ℂ

/-- Value and first variation of a product, in that order. -/
def cross (x y : Column) : Column := (x.1*y.1,x.2*y.1+x.1*y.2)

theorem cross_comm (x y : Column) : cross x y = cross y x := by
  apply Prod.ext <;> simp only [cross] <;> ring

theorem cross_zero {x y : Column} (hx : x.1 = 0) (hy : y.1 = 0) : cross x y = 0 := by
  apply Prod.ext <;> simp [cross,hx,hy]

variable (X Y Z W : Slot Ω)

def firstColumn : Column := (avg μ X.value,avg μ X.tangent)
def secondColumn : Column := (pair μ X.value Y.value,d2 μ X Y)
def thirdColumn : Column := (triple μ X.value Y.value Z.value,d3 μ X Y Z)
def fourthColumn : Column := (fourth μ X.value Y.value Z.value W.value,d4 μ X Y Z W)
def inputColumn : Column :=
  (triple μ X.value Y.value (Z.value*W.value),source3 μ X Y Z W)

theorem second_swap : secondColumn μ X Y = secondColumn μ Y X := by
  rw [secondColumn,secondColumn,pair_swap,d2_swap]

theorem third_cycle : thirdColumn μ X Y Z = thirdColumn μ Y Z X := by
  rw [thirdColumn,thirdColumn,d3_roll,triple_swap,triple_tail]

theorem input_split :
    inputColumn μ X Y Z W = fourthColumn μ X Y Z W +
      cross (thirdColumn μ X Y Z) (firstColumn μ W) +
      cross (thirdColumn μ X Y W) (firstColumn μ Z) +
      cross (secondColumn μ X Z) (secondColumn μ Y W) +
      cross (secondColumn μ X W) (secondColumn μ Y Z) := by
  apply Prod.ext
  · exact triple_product μ _ _ _ _
  simp only [inputColumn,fourthColumn,thirdColumn,secondColumn,firstColumn,cross,
    Prod.snd_add,product3]
  ring

end Critical.Tangent.Cubic.Feed.Scalar
