import Critical.TangentFourthPair
import Critical.TangentFourthWalk

noncomputable section
namespace Critical.TwoLoop.Return.Difference.Fourth
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovFourthRecoverFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
variable {ε τ C D A B T R : ℝ} {F G : I → ℂ} {Q : KineticMatrix}

variable {f : I → ℝ} {a b k : I}

def Cross (f : I → ℝ) (a b : I) := f (a+b)-f a-f b+f 0

def Control (f : I → ℝ) (T : ℝ) : Prop :=
  ∀ ds : List I, ds.length = 4 → ∀ k, |iter ds f k| ≤ T * tariff ds

theorem Control.nonneg (h : Control f T) : 0 ≤ T := by
  let d := axis 0
  have hc : 0 < cost d := by
    rw [cost_steps,Small.steps_eq (k := d) ⟨0,Or.inl rfl⟩]
    positivity
  have hu := h [d,d,d,d] rfl 0
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hu)
    (by simpa only [tariff,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using
      mul_pos hc (mul_pos hc (mul_pos hc hc)))

theorem cross_formula (he : ∀ l, f (-l) = f l) (a b k : I) :
    iter [a,b,k,-(a+b+k)] f 0 =
      -2 * (Cross f a (k+b)-Cross f a k-Cross f a b) := by
  have hs : -(a+b+k) + k = -(a+b) := by abel
  have ht : -(a+b+k) + b = -(a+k) := by abel
  have hu : -(a+b+k) + a = -(b+k) := by abel
  simp only [iter,diff,zero_add,hs,ht,hu,show -(a+b)+b = -a by abel,
    show -(a+b)+a = -b by abel,show -(a+k)+a = -k by abel,neg_add_cancel,he]
  simp only [Cross,add_comm,add_assoc,add_left_comm]
  ring

theorem Control.cross (h : Control f T) (he : ∀ l, f (-l) = f l)
    (ha : Small a) (hb : Small b) (k : I) :
    |Cross f a (k+b)-Cross f a k-Cross f a b| ≤
      4096*T*((steps k:ℝ)+1)^2 := by
  have hx := h [a,b,k,-(a+b+k)] rfl 0
  rw [cross_formula he,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at hx
  have ht := h.nonneg
  have hu : cost a ≤ 8 := (cost_bound a).trans_eq (by rw [ha.steps_eq];norm_num)
  have hv : cost b ≤ 8 := (cost_bound b).trans_eq (by rw [hb.steps_eq];norm_num)
  have hp : cost (-(a+b+k)) ≤ 8*((steps k:ℝ)+2) := by
    rw [cost_neg]
    refine (cost_bound _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hj := steps_subadd (a+b) k
    have hl := steps_subadd a b
    rw [ha.steps_eq,hb.steps_eq] at hl
    exact_mod_cast (show steps (a+b+k) ≤ steps k + 2 by omega)
  have hh : tariff [a,b,k,-(a+b+k)] ≤ 8 * (8 * ((8*(steps k:ℝ)) * (8*((steps k:ℝ)+2)))) := by
    simp only [tariff,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    have hn := cost_nonneg k
    have hn' := cost_nonneg (-(a+b+k))
    have hn'' := cost_nonneg b
    gcongr
    exact cost_bound k
  have hf := hx.trans (mul_le_mul_of_nonneg_left hh ht)
  nlinarith only [hf,ht,mul_nonneg ht (sq_nonneg ((steps k:ℝ)+1))]

end Critical.TwoLoop.Return.Difference.Fourth

