import Critical.AnnulusFreeMesh
import Mathlib.Algebra.Group.Fin.Basic

/-! Signed annular offsets on the periodic cell index set. The integer
coordinates have magnitudes L,...,2L−1 and each coordinate occurs with
both signs. The inequality 4L ≤ n prevents aliasing. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass
open scoped ENNReal FixedMass
local instance annularMeshSiteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 140000

abbrev Step (L : ℕ) := Fin 4 → Bool × Fin L

variable {n L : ℕ}

def offset (hm : 4*L ≤ n) (i : Step L) : Cell n := fun k =>
  if (i k).1 then ⟨(i k).2.val+L, by have := (i k).2.isLt; omega⟩
  else ⟨n-((i k).2.val+L), by have := (i k).2.isLt; omega⟩

def displacement (n : ℕ) (i : Step L) : UnitTorus := fun k =>
  ((if (i k).1 then ((i k).2.val:ℝ) + L else -(((i k).2.val:ℝ)+L)) / (n:ℝ) : ℝ)

def mirror (i : Step L) : Step L := fun k => (!(i k).1,(i k).2)

theorem mirror_twice : Function.Involutive (mirror (L:=L)) := by
  intro i
  funext k
  simp [mirror]

variable (hm : 4*L ≤ n)

theorem offset_injective : Function.Injective (offset hm) := by
  intro i j h
  funext k
  have he := congrArg Fin.val (congrFun h k)
  simp only [offset,apply_ite Fin.val] at he
  cases hi : i k with
  | mk a u =>
    cases hj : j k with
    | mk b v =>
      rw [hi,hj] at he
      cases a <;> cases b <;> simp at he ⊢ <;> omega

variable [NeZero n]

theorem offset_mirror (i : Step L) : offset hm (mirror i) = -offset hm i := by
  apply eq_neg_of_add_eq_zero_left
  funext k
  apply Fin.ext
  rw [Pi.add_apply,Fin.val_add_eq_ite]
  simp only [offset,mirror,apply_ite Fin.val,Pi.zero_apply,Fin.val_zero]
  have := (i k).2.isLt
  cases h : (i k).1 <;> simp <;> split <;> omega

theorem grid_add (i j : Cell n) :
    unitScreeningGridCentre n (i+j) =
      unitScreeningGridCentre n i + unitScreeningGridCentre n j := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  funext k
  change (((((i k + j k).val:ℝ) / n) : ℝ) : AddCircle (1:ℝ)) =
    (((i k).val/(n:ℝ):ℝ) : AddCircle (1:ℝ)) + (((j k).val/(n:ℝ):ℝ) : AddCircle (1:ℝ))
  rw [Fin.val_add_eq_ite]
  split_ifs with h
  · rw [Nat.cast_sub h,Nat.cast_add,sub_div,div_self hn.ne',AddCircle.coe_sub,
      AddCircle.coe_period (1:ℝ),sub_zero,add_div,AddCircle.coe_add]
  rw [Nat.cast_add,add_div,AddCircle.coe_add]

theorem offset_center (i : Step L) :
    unitScreeningGridCentre n (offset hm i) = displacement n i := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  funext k
  change (((offset hm i k).val/(n:ℝ):ℝ) : AddCircle (1:ℝ)) = _
  unfold offset displacement
  split_ifs
  · rw [Nat.cast_add]
  · have hl : (i k).2.val + L ≤ n := by have := (i k).2.isLt; omega
    rw [Nat.cast_sub hl,Nat.cast_add,sub_div,div_self hn.ne',AddCircle.coe_sub,
      AddCircle.coe_period (1:ℝ),zero_sub,neg_div,AddCircle.coe_neg]

theorem tile_offset (x : UnitTorus) (i : Cell n) (d : Step L) :
    tile x (i+offset hm d) = tile x i + displacement n d := by
  rw [tile,grid_add,offset_center,tile,add_assoc]

end Critical.Tangent.FreeSum
