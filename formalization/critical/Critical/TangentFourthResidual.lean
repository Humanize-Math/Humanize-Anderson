import Critical.TangentFourthRecover

noncomputable section
namespace Critical.TwoLoop.Return.Difference.Fourth
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovFourthResidualFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
variable {ε τ C D A B T R : ℝ} {F G : I → ℂ} {Q : KineticMatrix}

variable {f : I → ℝ} {a b k : I}

structure Residual (f : I → ℝ) (T : ℝ) : Prop where
  even : ∀ l, f (-l) = f l
  single : ∀ i, f (axis i) = f 0
  double : ∀ i j, i ≠ j → f (axis i+axis j) = f 0
  ctrl : Control f T

namespace Residual

theorem one (h : Residual f T) (ha : Small a) : f a = f 0 := by
  obtain ⟨i,rfl|rfl⟩ := ha
  · exact h.single i
  · exact (h.even _).trans (h.single _)

theorem signed (h : Residual f T) (ha : Small a) (hb : Small b) :
    Cross f a b = 0 ∨ Cross f a (-b) = 0 := by
  rw [Cross,Cross,h.one ha,h.one hb,h.one hb.neg]
  obtain ⟨i,rfl|rfl⟩ := ha <;> obtain ⟨j,rfl|rfl⟩ := hb
  · by_cases hi : i=j
    · subst j;right;rw [add_neg_cancel];ring
    · left;rw [h.double _ _ hi];ring
  · by_cases hi : i=j
    · subst j;left;rw [add_neg_cancel];ring
    · right;rw [neg_neg,h.double _ _ hi];ring
  · by_cases hi : i=j
    · subst j;left;rw [neg_add_cancel];ring
    · right;rw [← neg_add,h.even,h.double _ _ hi];ring
  · by_cases hi : i=j
    · subst j;right;rw [neg_neg,neg_add_cancel];ring
    · left;rw [← neg_add,h.even,h.double _ _ hi];ring

theorem base (h : Residual f T) (ha : Small a) (hb : Small b) :
    |Cross f a b| ≤ 16384*T := by
  rcases h.signed ha hb with he|he
  · rw [he,abs_zero]
    exact mul_nonneg (by norm_num) h.ctrl.nonneg
  have hh := h.ctrl.cross h.even ha hb (-b)
  rw [neg_add_cancel,show Cross f a 0 = 0 by simp [Cross],he,sub_zero,zero_sub,abs_neg,
    steps_neg,hb.steps_eq] at hh
  norm_num at hh
  linarith only [hh]

theorem edge (h : Residual f T) (ha : Small a) (k : I) :
    |Cross f a k| ≤ 20480*T*(steps k:ℝ)^3 := by
  suffices hh : ∀ n : ℕ, ∀ k : I, steps k = n → |Cross f a k| ≤ 20480*T*(n:ℝ)^3 from
    hh _ k rfl
  intro n
  induction n with
  | zero =>
    intro k hk
    simp [steps_zero hk,Cross]
  | succ n ih =>
    intro k hk
    obtain ⟨b,hb,l,rfl,hl⟩ := predecessor k (by intro hk';simp [hk',steps] at hk)
    have he : steps l = n := by omega
    have hu := h.ctrl.cross h.even ha hb l
    rw [he] at hu
    have hv := h.base ha hb
    have ht := h.ctrl.nonneg
    have hu' := ih _ he
    rw [Nat.cast_succ]
    have hb' : |Cross f a (l+b)| ≤ 4096*T*((n:ℝ)+1)^2 + 20480*T*(n:ℝ)^3 + 16384*T := by
      rw [abs_le] at hu hv hu' ⊢
      constructor <;> linarith only [hu,hv,hu']
    exact hb'.trans (by
      linarith only [show 0 ≤ T*(n:ℝ)^2 by positivity,show 0 ≤ T*(n:ℝ) by positivity])

theorem bound (h : Residual f T) (k : I) :
    |f k - f 0| ≤ 20480*T*(frequency k)^2 := by
  have ht := h.ctrl.nonneg
  suffices hh : ∀ n : ℕ, ∀ l : I, steps l = n → |f l - f 0| ≤ 20480*T*(n:ℝ)^4 by
    refine (hh _ k rfl).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hj := pow_le_pow_left₀ (Nat.cast_nonneg _) (steps_le k) 4
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul (Real.sqrt _),Real.sq_sqrt (show 0 ≤ frequency k from squareSum_nonneg _)] at hj
    exact hj
  intro n
  induction n with
  | zero =>
    intro l hl
    simp [steps_zero hl]
  | succ n ih =>
    intro l hl
    obtain ⟨b,hb,k,rfl,hk⟩ := predecessor l (by intro hl';simp [hl',steps] at hl)
    have he : steps k = n := by omega
    have hu := h.edge hb k
    rw [Cross,h.one hb,he,add_comm b k] at hu
    have hj := ih k he
    rw [Nat.cast_succ]
    have hf : |f (k+b)-f 0| ≤ 20480*T*((n:ℝ)^3 + n^4) := by
      rw [abs_le] at hu hj ⊢
      constructor <;> linarith only [hu,hj]
    refine hf.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith only [show 0 ≤ (n:ℝ)^3 by positivity,show 0 ≤ (n:ℝ)^2 by positivity,
      Nat.cast_nonneg (α := ℝ) n]
end Residual

end Critical.TwoLoop.Return.Difference.Fourth

