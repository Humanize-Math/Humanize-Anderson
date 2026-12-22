import PaperAlignment.CommonClock
import PaperAlignment.CommonDisplacement

/-! Two independent plans and screening methods at common input noise and parameters. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAcrossUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup}
variable {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open MatrixSmoothing
variable {σ A : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1}

structure Across (a : Course (Space Ω) m) (b : Course (Space Ω) m') (D : ℝ) : Prop where
  symbol : a.a = b.a
  nonneg : 0 ≤ D
  start : ∀ w, ‖(a.pre 0).V w - (b.pre 0).V w‖ ≤ D
  left : a.τ ≤ 9*b.τ
  right : b.τ ≤ 9*a.τ

theorem Across.symm (h : Across a b D) : Across b a D :=
  ⟨h.symbol.symm,h.nonneg,fun w => by rw [norm_sub_rev]; exact h.start w,h.right,h.left⟩


structure AcrossOffset (a : Course (Space Ω) m) (b : Course (Space Ω) m') (D : ℝ) : Prop where
  symbol : a.a = b.a
  time : a.τ ≤ 9*b.τ
  start : ∀ u w, Energy b u 0 w - Energy a u 0 w = D*‖u w‖^2

theorem StripChoice.across (h : StripChoice W φ m B M x a) {x' : Trajectory.Body}
    (h' : StripChoice W φ m' B M x' b) (v : Gauge W φ m B M) (u : Gauge W φ m' B M)
    (hx : Trajectory.Body.Safe β J M x) (hx' : Trajectory.Body.Safe β J M x')
    (he : x.2 = x'.2) : Across a b |x.1-x'.1| ∧ AcrossOffset a b (x'.1-x.1) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.origin v
  obtain ⟨g₁,g₂,g₃,g₄⟩ := h'.origin u
  have ha : (u.sample x').a = (v.sample x').a := rfl
  have hp : (u.sample x').pre 0 = (v.sample x').pre 0 := rfl
  have ht' : (u.sample x').τ = (v.sample x').τ := rfl
  obtain ⟨hf,hg,ht⟩ := actual_start v v hx hx' he
  have hh : Across a b |x.1-x'.1| := by
    refine ⟨h₁.trans (hf.trans (g₁.trans ha).symm),abs_nonneg _,?_,?_,?_⟩
    · rw [h₂,g₂,hp]
      exact hg
    · linarith only [ht,ht',h₄,g₃]
    · linarith only [ht,ht',g₄,h₃]
  refine ⟨hh,hh.symbol,hh.left,?_⟩
  have hd := mass_offset v hx hx.mass hx'.mass
  intro u w
  rw [Energy,Energy,h₂,g₂,hp]
  have hw := hd.start u w
  rw [he] at hw
  change Energy (v.sample x') u 0 w - Energy (v.sample (x.1,x'.2)) u 0 w =
    (x'.1-x.1)*‖u w‖^2 at hw
  rw [← he] at hw
  exact hw

variable {f : UnitTorus → UnitTorusL2}

theorem Across.kernel_split (h : Across a b D)
    (sa : Schedule W a n M) (sb : Schedule W b n' M)
    (hy : Solution a i t y) (hz : Solution b j t z)
    (w : Space Ω) (p : UnitTorus × UnitTorus) :
    legEntry y f w p - legEntry z f w p =
      legCost y z f w p ((b.pre 0).V w - (a.pre 0).V w) +
      (∑ k ∈ Finset.range j, sb.legInsertion y z f w p k) -
      (∑ k ∈ Finset.range i, sa.legInsertion y z f w p k) := by
  have ha := hy.symbol.trans (h.symbol.trans hz.symbol.symm)
  have ht := neg_injective (hy.time.trans hz.time.symm)
  have sub (T U : UnitTorusOperator) : legCost y z f w p (T-U) =
      legCost y z f w p T - legCost y z f w p U := by
    rw [legCost,ContinuousLinearMap.sub_apply,inner_sub_right,mul_sub]; rfl
  rw [legEntry_diff ha ht,hy.phase,hz.phase,sub,sub,sb.leg_cost,sa.leg_cost]
  abel

theorem Across.kernel_bound (h : Across a b D)
    (sa : Schedule W a n M) (sb : Schedule W b n' M)
    (hy : Solution a i t y) (hz : Solution b j t z)
    (w : Space Ω) (p : UnitTorus × UnitTorus) (hf : ∀ x, ‖f x‖ ≤ C/y.S^2) :
    ‖legEntry y f w p - legEntry z f w p‖ ≤
      y.S*D*(C/β)^2 +
      (∑ k ∈ Finset.range j, ‖sb.legInsertion y z f w p k‖) +
      (∑ k ∈ Finset.range i, ‖sa.legInsertion y z f w p k‖) := by
  rw [h.kernel_split sa sb hy hz]
  have ht := neg_injective (hy.time.trans hz.time.symm)
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    (legCost_initial ht w p hf (h.symm.start w)) (norm_sum_le _ _))) (norm_sum_le _ _))

end Critical.Shield.Reset
