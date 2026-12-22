import Critical.TransitArcScalarCycles

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)


variable (V : Channels Ω) (k l j i : I)



variable (a : RealAxis.HeatSymbol) (t : ℝ)
def lower :=
  coeff a t k • cross (circle μ V k l j) (diag μ V k) +
  coeff a t j • cross (circle μ V k l j) (diag μ V j) +
  coeff a t (k+j-l) • opposed μ V k l j +
  coeff a t l • cross (line μ V k l) (line μ V l j)

def leading :=
  lower μ V k j l a t + lower μ V j l k a t + lower μ V l k j a t

def corners := corner μ V k j l i + corner μ V j l k i + corner μ V l k j i

variable {μ V a t}

private theorem hit (k : I) (x : Column) :
    HasSum (fun i => coeff a t i • (if i = k then x else 0)) (coeff a t k • x) := by
  have he : (fun i => coeff a t i • (if i = k then x else 0)) =
      (fun i => if i = k then coeff a t k • x else 0) := by
    funext i
    by_cases h : i = k <;> simp [h]
  rw [he]
  exact hasSum_ite_eq k _

theorem lower_sum (h : Balanced μ V) :
    HasSum (fun i => coeff a t i • (split μ V k l j i - corner μ V k l j i))
      (lower μ V k l j a t) := by
  refine HasSum.congr_fun ((((hit (a:=a) (t:=t) k (cross (circle μ V k l j) (diag μ V k))).add
    (hit j (cross (circle μ V k l j) (diag μ V j)))).add
    (hit (k+j-l) (opposed μ V k l j))).add (hit l (cross (line μ V k l) (line μ V l j)))) ?_
  intro i
  simp only [split_terms k l j i h,← smul_add]
  congr 1
  abel

theorem leading_sum (h : Balanced μ V) :
    HasSum (fun i => coeff a t i • (cycles μ V k l j i - corners μ V k l j i))
      (leading μ V k l j a t) := by
  refine HasSum.congr_fun (((lower_sum (a:=a) (t:=t) k j l h).add
    (lower_sum j l k h)).add (lower_sum l k j h)) ?_
  intro i
  simp only [cycles,corners,← smul_add]
  congr 1
  abel

end Critical.Tangent.Cubic.Feed.Scalar
