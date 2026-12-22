import Critical.PivotTensor
import Critical.TangentFourthResidual

noncomputable section
namespace Critical.TwoLoop.Return.Difference.Fourth
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovFourthProjectionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
variable {ε τ C D A B T R : ℝ} {F G : I → ℂ} {Q : KineticMatrix}

open TwoLoop.Physical (bowl bowl_even bowl_zero)
open Tangent.Match (project exact_quadratic indices)

variable {f g : I → ℝ} {a b k : I}

theorem iter_sub (ds : List I) (f g : I → ℝ) :
    iter ds (fun k => f k - g k) = fun k => iter ds f k - iter ds g k := by
  induction ds generalizing f g with
  | nil => rfl
  | cons d ds ih =>
    simp only [iter]
    rw [show diff d (fun k => f k - g k) = (fun k => diff d f k - diff d g k) by
      funext k; unfold diff; ring]
    exact ih _ _

private theorem three (G : KineticMatrix) (a b k x : I) :
    iter [a,b,k] (bowl G) x = 0 := by
  simp only [iter,diff,bowl,matrixForm,← Finset.sum_neg_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  simp only [periodicFrequency,gridPoint,Pi.add_apply,Int.cast_add]
  ring

theorem fourth_zero (G : KineticMatrix) (ds : List I) (hd : ds.length = 4) (x : I) :
    iter ds (bowl G) x = 0 := by
  rcases ds with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,ds⟩⟩⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at hd
  all_goals try omega
  change iter [a,b,c] (bowl G) (x+d) - iter [a,b,c] (bowl G) x = 0
  rw [three,three,sub_self]

theorem Control.remove (h : Control f T) (G : KineticMatrix) :
    Control (fun k => f k - bowl G k) T := by
  intro ds hd x
  simp only [iter_sub,fourth_zero G ds hd,sub_zero]
  exact h ds hd x

private theorem vanish (hp : project f = 0) (i j : Fin 4) (hij : i ≤ j) :
    Physical.matrix f i j = 0 := by
  let a : Record.Upper := ⟨(i,j),hij⟩
  have hh := congrFun hp (indices a)
  change Physical.matrix f (indices.symm (indices a)).1.1 (indices.symm (indices a)).1.2 = 0 at hh
  rw [Equiv.symm_apply_apply] at hh
  exact hh

private theorem vanish_one (hp : project f = 0) (he : ∀ l, f (-l) = f l) (i : Fin 4) :
    f (axis i) = f 0 := by
  have h := vanish hp i i le_rfl
  simp only [Physical.matrix,Matrix.of_apply,Critical.Coordinates.extract,if_true,
    Physical.diff,direction,he,add_self_div_two] at h
  have hu := zero_lt_one.trans_le unit_range.1
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hu.ne')).symm

private theorem vanish_two (hp : project f = 0) (he : ∀ l, f (-l) = f l)
    (i j : Fin 4) (hi : i ≠ j) : f (axis i + axis j) = f 0 := by
  have hm (r s : Fin 4) (hrs : r < s) : f (axis r + axis s) = f 0 := by
    have h := vanish hp r s hrs.le
    simp only [Physical.matrix,Matrix.of_apply,Critical.Coordinates.extract,if_neg hrs.ne,
      Physical.diff,direction,if_true,he,add_self_div_two,vanish_one hp he,
      sub_self,zero_div,sub_zero] at h
    have hu := zero_lt_one.trans_le unit_range.1
    rw [div_eq_zero_iff] at h
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp (h.resolve_right (by norm_num))).resolve_right
      hu.ne')).symm
  rcases lt_or_gt_of_ne hi with hn|hn
  · exact hm i j hn
  · rw [add_comm]; exact hm j i hn

/-- Restoring both the mass and the ten measured components of the
principal symbol costs four powers of frequency, uniformly on the lattice. -/
theorem Control.recover (h : Control f T) (he : ∀ l, f (-l) = f l) (k : I) :
    |f k - f 0 - bowl (Tangent.Match.tensor (project f)) k| ≤
      20480*T*(frequency k)^2 := by
  let G := Tangent.Match.tensor (project f)
  let r := fun j => f j - bowl G j
  have hp : project r = 0 := by
    change project (f-bowl (Tangent.Match.tensor (project f))) = 0
    rw [map_sub,exact_quadratic,sub_self]
  have hv (l) : r (-l) = r l := by simp only [r,he,bowl_even]
  have hu : Residual r T := ⟨hv,vanish_one hp hv,vanish_two hp hv,h.remove G⟩
  have hx := hu.bound k
  simp only [r,bowl_zero,sub_zero] at hx
  rw [sub_right_comm]
  exact hx

end Critical.TwoLoop.Return.Difference.Fourth

