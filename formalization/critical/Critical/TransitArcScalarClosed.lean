import Critical.TransitArcScalarColumnProduct

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)


variable (V : Channels Ω) (k l j i : I)

def diag := firstColumn μ (V k k)
def line := secondColumn μ (V k l) (V l k)
def circle := thirdColumn μ (V k l) (V l j) (V j k)
def corner := fourthColumn μ (V k l) (V l j) (V j i) (V i k)
def split := inputColumn μ (V k l) (V l j) (V j i) (V i k)

def opposed :=
  let v := k+j-l
  cross (secondColumn μ (V k l) (V j v)) (secondColumn μ (V l j) (V v k))

theorem line_swap : line μ V k l = line μ V l k := second_swap μ _ _
theorem circle_cycle : circle μ V k l j = circle μ V l j k := third_cycle μ _ _ _

variable {μ V}
theorem split_terms (h : Balanced μ V) :
    split μ V k l j i = corner μ V k l j i +
      (if i = k then cross (circle μ V k l j) (diag μ V k) else 0) +
      (if i = j then cross (circle μ V k l j) (diag μ V j) else 0) +
      (if i = k+j-l then opposed μ V k l j else 0) +
      (if i = l then cross (line μ V k l) (line μ V l j) else 0) := by
  have ha :
      cross (thirdColumn μ (V k l) (V l j) (V j i)) (firstColumn μ (V i k)) =
        if i = k then cross (circle μ V k l j) (diag μ V k) else 0 := by
    split
    · subst i;rfl
    rename_i hi
    refine cross_zero (h.three k l l j j i ?_) (h.one _ _ hi)
    exact fun hh => hi (add_right_cancel
      (show i + (l+j) = k + (l+j) by rw [add_comm i,← hh,add_assoc]))
  have hb :
      cross (thirdColumn μ (V k l) (V l j) (V i k)) (firstColumn μ (V j i)) =
        if i = j then cross (circle μ V k l j) (diag μ V j) else 0 := by
    split
    · subst i;rfl
    rename_i hi
    refine cross_zero (h.three k l l j i k ?_) (h.one _ _ (Ne.symm hi))
    exact fun hh => hi (add_left_cancel
      (show k+l+i = k+l+j by rw [hh,add_comm _ k,add_assoc]))
  have hc :
      cross (secondColumn μ (V k l) (V j i)) (secondColumn μ (V l j) (V i k)) =
        if i = k+j-l then opposed μ V k l j else 0 := by
    split
    · subst i;rfl
    rename_i hi
    have he : k+j ≠ l+i := fun hh => hi (eq_sub_of_add_eq (by rw [add_comm];exact hh.symm))
    exact cross_zero (h.two k l j i he) (h.two l j i k (by rw [add_comm j k];exact he.symm))
  have hd :
      cross (secondColumn μ (V k l) (V i k)) (secondColumn μ (V l j) (V j i)) =
        if i = l then cross (line μ V k l) (line μ V l j) else 0 := by
    split
    · subst i;rfl
    rename_i hi
    exact cross_zero (h.two k l i k (by rw [add_comm l k];exact fun hx => hi (add_left_cancel hx)))
      (h.two l j j i (by rw [add_comm j i];exact fun hx => hi (add_right_cancel hx.symm)))
  rw [split,input_split,ha,hb,hc,hd]
  rfl

end Critical.Tangent.Cubic.Feed.Scalar
