import Critical.SpatialRestartTiltSpec

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 550000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℕ → ℝ → Channels Ω}
variable {K N σ d e r s u : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)
open LinearFlow.Meter (metricSymbol)
open Warm (leg shade shade_pos)
local notation "I" => Grid 4
local notation "H" => Origin.root N
variable {k i j l : I}

namespace Tilt

variable (μ V)
def port (i j k l : I) := secondColumn μ (V i j) (V k l)
def elbow (i j k l w : I) := thirdColumn μ (V i j) (V k w) (V w l)
def part (i j k l w : I) : Column :=
  (pair μ (V i j).value ((V k w).value*(V w l).value),source2 μ (V i j) (V k w) (V w l))
def force (i j k l w : I) := elbow μ V i j k l w + elbow μ V k l i j w
def poles (a : RealAxis.HeatSymbol) (t : ℝ) (i j k l : I) : Column :=
  let c := port μ V i j k l
  let d := fun p => coeff a t p • cross c (diag μ V p)
  d i + d j + d k + d l

variable {μ V}
theorem flipped (i j k l : I) : port μ V i j k l = port μ V k l i j :=
  second_swap μ _ _

theorem expanded (X Y Z : Slot Ω) :
    (pair μ X.value (Y.value*Z.value),source2 μ X Y Z) =
      thirdColumn μ X Y Z + cross (secondColumn μ X Y) (firstColumn μ Z) +
      cross (secondColumn μ X Z) (firstColumn μ Y) := by
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,firstColumn,secondColumn,
    thirdColumn,cross,pair_product,product2]
  ring

theorem resolve (h : Balanced μ V) (b : i+k = j+l) (w : I) :
    part μ V i j k l w = elbow μ V i j k l w +
      (if w = l then cross (port μ V i j k l) (diag μ V l) else 0) +
      (if w = k then cross (port μ V i j k l) (diag μ V k) else 0) := by
  have hr : cross (secondColumn μ (V i j) (V k w)) (firstColumn μ (V w l)) =
      if w = l then cross (port μ V i j k l) (diag μ V l) else 0 := by
    split
    · subst w; rfl
    rename_i hw
    exact cross_zero (h.two i j k w (fun e => hw (add_left_cancel (e.symm.trans b))))
      (h.one _ _ hw)
  have hl : cross (secondColumn μ (V i j) (V w l)) (firstColumn μ (V k w)) =
      if w = k then cross (port μ V i j k l) (diag μ V k) else 0 := by
    split
    · subst w; rfl
    rename_i hw
    exact cross_zero (h.two i j w l (fun e => hw (add_left_cancel (e.trans b.symm))))
      (h.one _ _ (Ne.symm hw))
  rw [part,expanded,hr,hl]
  rfl

private theorem pole (i : I) (c : Column) :
    HasSum (fun w => coeff a t w • (if w = i then c else 0)) (coeff a t i • c) := by
  refine (hasSum_ite_eq i (coeff a t i • c)).congr_fun ?_
  intro w
  by_cases hw : w = i <;> simp [hw,eq_comm]

theorem sum (h : Balanced μ V) (b : i+k = j+l) :
    HasSum (fun w => coeff a t w •
      (part μ V i j k l w + part μ V k l i j w - force μ V i j k l w))
      (poles μ V a t i j k l) := by
  let f := fun u => cross (port μ V i j k l) (diag μ V u)
  have b' : k+i = l+j := by rw [add_comm k,b,add_comm]
  refine HasSum.congr_fun ((((pole (a:=a) (t:=t) i (f i)).add
    (pole j (f j))).add (pole k (f k))).add (pole l (f l))) ?_
  intro w
  simp only [resolve h b w,resolve h b' w,force,flipped (μ:=μ) (V:=V) k l i j,
    ← smul_add,f]
  congr 1
  abel

end Tilt
end Critical.Tangent.Cubic.Feed.Scalar

