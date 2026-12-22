import Critical.TangentFourthGreen

noncomputable section
namespace Critical.TwoLoop.Return.Difference.Fourth
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovFourthPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
variable {ε τ C D A B T R : ℝ} {F G : I → ℂ} {Q : KineticMatrix}

variable {f g : I → ℝ} {a : ℝ} {J : I → ℝ}

theorem iter_add (ds : List I) (f g : I → ℝ) :
    iter ds (fun k => f k + g k) = fun k => iter ds f k + iter ds g k := by
  induction ds generalizing f g with
  | nil => rfl
  | cons d ds ih =>
    simp only [iter]
    rw [show diff d (fun k => f k + g k) = (fun k => diff d f k + diff d g k) by
      funext k; unfold diff; ring]
    exact ih _ _

theorem iter_scale (ds : List I) (a : ℝ) (f : I → ℝ) :
    iter ds (fun k => a * f k) = fun k => a * iter ds f k := by
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih =>
    simp only [iter]
    rw [show diff d (fun k => a * f k) = (fun k => a * diff d f k) by
      funext k; unfold diff; ring]
    exact ih _

def Bound (J f : I → ℝ) (C : ℝ) : Prop :=
  ∀ s : Finset I, |∑ k ∈ s, J k * f k| ≤ C

theorem Bound.add (u : Bound J f A) (v : Bound J g B) :
    Bound J (fun k => f k + g k) (A+B) := by
  intro s
  simp only [mul_add,Finset.sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add (u s) (v s))

theorem Bound.scale (u : Bound J f A) (a : ℝ) :
    Bound J (fun k => a*f k) (|a| *A) := by
  intro s
  simp only [mul_left_comm (J _) a,← Finset.mul_sum,abs_mul]
  exact mul_le_mul_of_nonneg_left (u s) (abs_nonneg _)

theorem Bound.mono (u : Bound J f A) (h : A ≤ B) : Bound J f B :=
  fun s => (u s).trans h

def tensor (F G : I → ℂ) (k : I) := (F k).re * (G k).re

theorem Shape.tensor_cost (h : Shape ε R D A F) (v : Shape ε R D B G)
    (hp : 0 < ε) (ht : 0 < τ) (hQ : matrixCube Q (1/8)) :
    Bound (K Q τ) (tensor F G) ((D+Stay.traceMass)*(A*B)/ε^2) := by
  intro s
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans
    (Fourth.weighted h v hp ht hQ s))
  intro k _
  rw [tensor,abs_mul,abs_of_pos (K_pos ht hQ _),abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
    (by positivity) (norm_nonneg _)) (K_pos ht hQ _).le

def tariff (ds : List I) : ℝ := (ds.map cost).prod

theorem tariff_nonneg (ds : List I) : 0 ≤ tariff ds := by
  induction ds with
  | nil => exact zero_le_one
  | cons d ds ih => exact mul_nonneg (cost_nonneg d) ih

theorem Shape.advance (hp : 0 < ε) (ht : 0 < τ) (hQ : matrixCube Q (1/8)) (ds : List I)
    (h : Shape ε R D A F) (v : Shape ε R D B G) :
    Bound (K Q τ) (iter ds (tensor F G))
      ((2*ε*R)^ds.length * tariff ds * ((D+Stay.traceMass)*(A*B)/ε^2)) := by
  induction ds generalizing A B F G with
  | nil =>
    simp only [List.length_nil,pow_zero,tariff,List.map_nil,List.prod_nil,one_mul,iter]
    exact h.tensor_cost v hp ht hQ
  | cons d ds ih =>
    have he : Fourth.diff d (tensor F G) =
        fun k => tensor (Fourth.diff d F) (Fourth.shift d G) k + tensor F (Fourth.diff d G) k := by
      funext k
      simp only [Fourth.diff,tensor,Fourth.shift,Complex.sub_re]
      ring
    rw [iter,he,iter_add]
    refine ((ih (h.diff hp d) (v.shift d)).add (ih h (v.diff hp d))).mono ?_
    rw [List.length_cons,pow_succ,show tariff (d::ds) = cost d * tariff ds from rfl]
    exact le_of_eq (by ring)

end Critical.TwoLoop.Return.Difference.Fourth

