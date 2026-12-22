import Critical.TransitArcSourceSplit

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)


/-- The two uncontracted coordinates of the covariance. -/
def plain (μ : Measure Ω) (V : Channels Ω) (k l : I) := pair μ (V k l).value (V l k).value

def marked (μ : Measure Ω) (V : Channels Ω) (k l : I) := d2 μ (V k l) (V l k)

def triangle (μ : Measure Ω) (V : Channels Ω) (k l j : I) :=
  triple μ (V l k).value (V k j).value (V j l).value

def variation (μ : Measure Ω) (V : Channels Ω) (k l j : I) :=
  d3 μ (V l k) (V k j) (V j l)

theorem plain_swap (μ : Measure Ω) (V : Channels Ω) (k l : I) :
    plain μ V l k = plain μ V k l := pair_swap μ _ _

theorem marked_swap (μ : Measure Ω) (V : Channels Ω) (k l : I) :
    marked μ V l k = marked μ V k l := d2_swap _ _

theorem plain_chain (h : Balanced μ V) (k l j : I) :
    pair μ (V l k).value ((V k j).value * (V j l).value) =
      triangle μ V k l j + (if j = k then plain μ V k l * Z μ V k else 0) +
        (if j = l then plain μ V k l * Z μ V l else 0) := by
  have he : pair μ (V l k).value (V k j).value * avg μ (V j l).value =
      if j = l then plain μ V k l * Z μ V l else 0 := by
    split
    · subst j
      rw [← plain_swap]; rfl
    rename_i hj
    rw [h.one j l hj,mul_zero]
  have hf : pair μ (V l k).value (V j l).value * avg μ (V k j).value =
      if j = k then plain μ V k l * Z μ V k else 0 := by
    split
    · subst j
      rw [← plain_swap]; rfl
    rename_i hj
    rw [h.one k j (Ne.symm hj),mul_zero]
  rw [pair_product,he,hf,add_right_comm]
  rfl

def vertex (μ : Measure Ω) (V : Channels Ω) (k l j : I) :=
  marked μ V k l * Z μ V j + plain μ V k l * B μ V j

theorem marked_chain (h : Balanced μ V) (k l j : I) :
    source2 μ (V l k) (V k j) (V j l) =
      variation μ V k l j + (if j = k then vertex μ V k l k else 0) +
        (if j = l then vertex μ V k l l else 0) := by
  have he : d2 μ (V l k) (V k j) * avg μ (V j l).value +
      pair μ (V l k).value (V k j).value * avg μ (V j l).tangent =
      if j = l then vertex μ V k l l else 0 := by
    split
    · subst j
      rw [vertex,← plain_swap,← marked_swap]; rfl
    rename_i hj
    have hu : l+k ≠ k+j := fun hx => hj (add_left_cancel ((add_comm k l).trans hx)).symm
    rw [h.one j l hj,h.two l k k j hu,mul_zero,zero_mul,add_zero]
  have hf : d2 μ (V l k) (V j l) * avg μ (V k j).value +
      pair μ (V l k).value (V j l).value * avg μ (V k j).tangent =
      if j = k then vertex μ V k l k else 0 := by
    split
    · subst j
      rw [vertex,← plain_swap,← marked_swap]; rfl
    rename_i hj
    have hu : l+j ≠ k+l := fun hx => hj (add_left_cancel (hx.trans (add_comm k l)))
    rw [h.one k j (Ne.symm hj),h.two l k j l hu,mul_zero,zero_mul,add_zero]
  rw [product2,← he,← hf,variation]
  ring

end Critical.Tangent.Cubic.Feed
