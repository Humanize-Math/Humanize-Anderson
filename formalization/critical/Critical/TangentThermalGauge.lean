import Critical.TangentFourthGauge

/-! Scale dependent norm at the two external heat factors. At the initial
board the stronger estimate without smoothing is retained. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference.Fourth
open PAM4D FixedMass MeasureTheory
open scoped FixedMass
local notation "I" => Grid 4
variable {f g : I → ℝ} {a b s t u v : ℝ}

namespace Thermal

def damp (s : ℝ) (k : I) := Real.exp (-(s/16)*frequency k)

theorem pos (s : ℝ) (k : I) : 0 < damp s k := Real.exp_pos _

theorem mono (h : s ≤ t) (k : I) : damp t k ≤ damp s k :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (div_le_div_of_nonneg_right h (by norm_num))) (squareSum_nonneg _))

@[simp] theorem zero (k : I) : damp 0 k = 1 := by simp [damp]

theorem le_one (h : 0 ≤ s) (k : I) : damp s k ≤ 1 :=
  (mono h k).trans_eq (zero k)

def size (s : ℝ) (f : I → ℝ) := ⨆ k : I, damp s k * |remainder f k| / (1 + frequency k)^2

def limit (s t : ℝ) (f : I → ℝ) := size s f / t

def cut (i : ℕ) (s : ℝ) := if i = 0 then 0 else s

theorem cut_bounds (i : ℕ) (hs : 0 ≤ s) : 0 ≤ cut i s ∧ cut i s ≤ s := by
  unfold cut
  split <;> simp [hs]

@[simp] theorem cut_succ (i : ℕ) (t : ℝ) : cut (i+1) t = t := by simp [cut]

@[simp] theorem limit_zero (t : ℝ) (f : I → ℝ) : limit 0 t f = Fourth.limit t f := by
  simp [limit,size,Fourth.limit,Fourth.size]

theorem limit_nonnegative (s : ℝ) (ht : 0 ≤ t) (f : I → ℝ) : 0 ≤ limit s t f := by
  refine div_nonneg ?_ ht
  unfold size
  by_cases hb : BddAbove (Set.range (fun k : I =>
      damp s k * |remainder f k| / (1 + frequency k)^2))
  · exact (div_nonneg (mul_nonneg (pos s 0).le (abs_nonneg _)) (sq_nonneg _)).trans (le_ciSup hb 0)
  rw [Real.iSup_of_not_bddAbove hb]

structure Estimate (s : ℝ) (f : I → ℝ) (T : ℝ) : Prop where
  pos : 0 ≤ T
  test : ∀ k : I, damp s k * |remainder f k| ≤ T*(1+frequency k)^2

namespace Estimate

theorem heat (h : Fourth.Estimate f a) (hs : 0 ≤ s) : Estimate s f a :=
  ⟨h.pos,fun k => (mul_le_of_le_one_left (abs_nonneg _) (le_one hs k)).trans (h.test k)⟩

theorem add (h : Estimate s f a) (p : Estimate s g b) : Estimate s (f+g) (a+b) := by
  refine ⟨add_nonneg h.pos p.pos,fun k => ?_⟩
  rw [remainder_add,add_mul]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Thermal.pos s k).le).trans ?_
  rw [mul_add]
  exact add_le_add (h.test k) (p.test k)

theorem later (h : Estimate s f a) (hs : s ≤ t) : Estimate t f a :=
  ⟨h.pos,fun k => (mul_le_mul_of_nonneg_right (mono hs k) (abs_nonneg _)).trans (h.test k)⟩

theorem weaken (h : Estimate s f a) (hs : a ≤ b) : Estimate s f b :=
  ⟨h.pos.trans hs,fun k => (h.test k).trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))⟩

theorem scalar (h : Estimate s f a) (k : I) :
    damp s k * |remainder f k| / (1+frequency k)^2 ≤ a := by
  have hn : 0 ≤ frequency k := squareSum_nonneg _
  exact (div_le_iff₀ (by positivity)).mpr (h.test k)

theorem upper (h : Estimate s f a) : size s f ≤ a := ciSup_le h.scalar

theorem sharp (h : Estimate s f a) : Estimate s f (size s f) := by
  have hh (k : I) : damp s k * |remainder f k| / (1+frequency k)^2 ≤ size s f :=
    le_ciSup (f := fun k : I => damp s k * |remainder f k|/(1+frequency k)^2)
      (show BddAbove _ from ⟨a,by rintro _ ⟨l,rfl⟩;exact h.scalar l⟩) k
  refine ⟨(div_nonneg (mul_nonneg (Thermal.pos s 0).le (abs_nonneg _))
    (sq_nonneg _)).trans (hh 0),fun k => ?_⟩
  have hn : 0 ≤ frequency k := squareSum_nonneg _
  exact (div_le_iff₀ (by positivity)).mp (hh k)

theorem read (h : Estimate s f a) (ht : 0 < t) (k : I) :
    damp s k * |remainder f k| ≤ t*limit s t f*(1+frequency k)^2 := by
  rw [limit,mul_div_cancel₀ _ ht.ne']
  exact h.sharp.test k

theorem transport (h : Estimate u f a) (hs : 0 < s) (ht : 0 < t)
    (hu : u ≤ v) (p : Estimate v (g-f) (t*b)) :
    limit v t g ≤ s/t*limit u s f + b := by
  have hh := (h.sharp.later hu).add p
  rw [add_sub_cancel] at hh
  refine (div_le_div_of_nonneg_right hh.upper ht.le).trans_eq ?_
  unfold limit
  field_simp
  ring

end Estimate
end Thermal
end Critical.TwoLoop.Return.Difference.Fourth

