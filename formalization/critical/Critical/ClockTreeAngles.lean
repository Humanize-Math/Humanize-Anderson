import Critical.ClockTreeChord

/-! Reversal and centering in the three orientation tests. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}


open Shield.Alarm.Mass.Force.Mean



open Shield.Alarm.Mass.Force.Mean.Tree PairHeat
namespace Triple



open Quadrature

open Twist


theorem neck_read (x : ℝ) (m k l : Grid 4) (u : Vertices) :
    test x (neck m k l) u = Projection.read x k (u (0,false),u (2,true)) *
      Projection.read x m (u (2,false),u (1,true)) *
      Projection.read x l (u (1,false),u (0,true)) := by
  rw [← diagonal_read,← diagonal_read,← diagonal_read]
  simp only [test,Fin.prod_univ_three,show neck m k l 0 = (k,l) from rfl,
    show neck m k l 1 = (l,m) from rfl,show neck m k l 2 = (m,k) from rfl,read,mul_inv]
  ring

theorem row_read (x : ℝ) (k l : Grid 4) (u : Vertices) :
    test x (row k l) u = Projection.read x k (u (0,false),u (1,true)) *
      Projection.read x l (u (1,false),u (0,true)) := by
  rw [← diagonal_read,← diagonal_read]
  have hz (p : Pair) : read x (0,0) p = 1 := (diagonal_read x 0 p).trans (Projection.read_zero x p)
  simp only [test,Fin.prod_univ_three,show row k l 0 = (k,l) from rfl,
    show row k l 1 = (l,k) from rfl,show row k l 2 = (0,0) from rfl,hz,mul_one]
  simp only [read,mul_inv]
  ring

theorem col_read (x : ℝ) (k l : Grid 4) (u : Vertices) :
    test x (col k l) u = Projection.read x k (u (2,false),u (2,true)) *
      Projection.read x l (u (1,false),u (0,true)) := by
  have he (k : Grid 4) (p : Pair) : Projection.read x k p = read x (k,k) p := (diagonal_read x k p).symm
  have hz : read x (0,0) (u (0,false),u (1,true)) = 1 :=
    (diagonal_read x 0 _).trans (Projection.read_zero x _)
  rw [← one_mul (Projection.read x k _),← hz,he,he]
  simp only [test,Fin.prod_univ_three,show col k l 0 = (0,l) from rfl,
    show col k l 1 = (l,0) from rfl,show col k l 2 = (k,k) from rfl,read,mul_inv]
  ring

variable {X : Legs → ℝ} (he : ∀ k, conserved k → X (-k) = X k)

include he in
theorem forward_chord (k l : Grid 4) :
    forward X k l = (chord X (fun m => neck 0 m l) k + chord X (fun m => neck 0 m (-l)) k)/2 := by
  have hh (k l) : X (neck 0 (-k) (-l)) = X (neck 0 k l) := by
    rw [show neck 0 (-k) (-l) = -neck 0 k l by
      funext i; fin_cases i <;> simp [neck],he _ (neck_conserved _ _ _)]
  have he' : X (neck 0 (-k) l) = X (neck 0 k (-l)) := by simpa using hh k (-l)
  simp only [forward,rotate,sym,chord,hh,he']
  ring

include he in
theorem side_chord (k l : Grid 4) :
    side X k l = ((chord X (fun m => row m l) k + chord X (fun m => row m (-l)) k)/2 +
      (chord X (fun m => col m l) k + chord X (fun m => col m (-l)) k)/2)/2 := by
  have hh (k l) : X (row (-k) (-l)) = X (row k l) := by
    rw [show row (-k) (-l) = -row k l by
      funext i; fin_cases i <;> simp [row],he _ (row_conserved _ _)]
  have hv (k l) : X (col (-k) (-l)) = X (col k l) := by
    rw [show col (-k) (-l) = -col k l by
      funext i; fin_cases i <;> simp [col],he _ (col_conserved _ _)]
  have hh' : X (row (-k) l) = X (row k (-l)) := by simpa using hh k (-l)
  have hv' : X (col (-k) l) = X (col k (-l)) := by simpa using hv k (-l)
  simp only [side,stripe,rotate,sym,chord,hh,hv,hh',hv',
    show ∀ l, row 0 l = neck 0 0 l from fun _ => rfl,
    show ∀ l, col 0 l = neck 0 0 l from fun _ => rfl]
  ring

theorem turn_chord (X : Legs → ℝ) (m k l : Grid 4) :
    turn X m k l = (chord X (fun n => neck n k l) m + chord X (fun n => neck n k (-l)) m)/2 := by
  simp only [turn,rotate,sym,chord]
  ring

end Triple
end Critical.TwoLoop.Physical.Character

