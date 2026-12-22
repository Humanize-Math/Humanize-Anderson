import Critical.TransitArcScalarPoles

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)


variable (V : Channels Ω) (k l j i : I)



variable (a : RealAxis.HeatSymbol) (t : ℝ)

variable {μ V a t}

def speeds (μ : Measure Ω) (Y : ℝ → Channels Ω) (t : ℝ) (k l j : I) : Column :=
  (deriv (fun z => triangle μ (Y z) k l j) t,deriv (fun z => variation μ (Y z) k l j) t)

theorem corner_sum {Y : ℝ → Channels Ω}
    (h : Balanced μ (Y t))
    (hf : Trace a t (fun z => triangle μ (Y z) k l j)
      (fun i => (cycles μ (Y t) k l j i).1))
    (hg : Trace a t (fun z => variation μ (Y z) k l j)
      (fun i => (cycles μ (Y t) k l j i).2)) :
    HasSum (fun i => coeff a t i • corners μ (Y t) k l j i)
      (speeds μ Y t k l j - leading μ (Y t) k l j a t) := by
  have he : HasSum (fun i => coeff a t i • cycles μ (Y t) k l j i) (speeds μ Y t k l j) :=
    hf.series.prodMk hg.series
  refine HasSum.congr_fun (he.sub (leading_sum k l j h)) ?_
  intro i
  rw [smul_sub,sub_sub_cancel]

def leftPair (μ : Measure Ω) (V : Channels Ω) (k : I) :=
  secondColumn μ (V 0 k) (V 0 (-k))
def rightPair (μ : Measure Ω) (V : Channels Ω) (k : I) :=
  secondColumn μ (V k 0) (V (-k) 0)
def offsetPair (μ : Measure Ω) (V : Channels Ω) (k : I) :=
  secondColumn μ (V 0 0) (V k k)

def sixPairs (μ : Measure Ω) (V : Channels Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (k : I) :=
  let c := line μ V 0 k
  coeff a t (-k) • cross (leftPair μ V k) (rightPair μ V k) +
  coeff a t k • cross c c +
  (2*coeff a t k) • cross (offsetPair μ V k) c +
  (2*coeff a t 0) • cross (line μ V 0 0) c

def threeMeans (μ : Measure Ω) (V : Channels Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (k : I) :=
  let c := circle μ V 0 0 k
  (4*coeff a t 0) • cross c (diag μ V 0) +
  (2*coeff a t k) • cross c (diag μ V k)

theorem leading_zero :
    leading μ V 0 0 k a t = threeMeans μ V a t k + sixPairs μ V a t k := by
  have h₀ : opposed μ V 0 k 0 = cross (leftPair μ V k) (rightPair μ V k) := by
    simp only [opposed,zero_add,zero_sub,leftPair,rightPair]
  have h₁ : opposed μ V 0 0 k = cross (offsetPair μ V k) (line μ V 0 k) := by
    simp only [opposed,zero_add,sub_zero,offsetPair,line]
  have h₂ : opposed μ V k 0 0 = cross (offsetPair μ V k) (line μ V 0 k) := by
    simp only [opposed,add_zero,sub_zero]
    rw [cross_comm,second_swap μ (V k 0) (V 0 k)]
    rfl
  simp only [leading,lower,h₀,h₁,h₂,zero_add,add_zero,zero_sub,sub_zero,
    circle_cycle μ V 0 k 0,circle_cycle μ V k 0 0,line_swap μ V k 0,threeMeans,sixPairs,
    cross_comm (line μ V 0 k) (line μ V 0 0)]
  module

end Critical.Tangent.Cubic.Feed.Scalar
