import Critical.OriginSupport

/-! A common summable envelope controls the variation of each
of the fifteen sixth-order pairings. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 290000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {i j : Cutoff}
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

variable {Q : KineticMatrix} {τ g q : ℝ}
open Ward
open Wick


namespace Wick
local notation "Freq" => (Fin 4 → ℤ)
variable {Y : Type*} {s : Finset Y} {h L M D : ℝ} {w : Freq → ℝ}


def Difference (s : Finset Y) (F : Cutoff → Y → ℂ) (i j : Cutoff) (D : ℝ) :=
  Cost s (fun v => F i v - F j v) D

theorem Difference.add {F G : Cutoff → Y → ℂ} {B : ℝ}
    (hf : Difference s F i j D) (hg : Difference s G i j B) :
    Difference s (fun t v => F t v + G t v) i j (D+B) := by
  unfold Difference at *
  simp_rw [add_sub_add_comm (F i _) (G i _) (F j _) (G j _)]
  exact hf.plus hg

theorem difference_pair (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (p : Envelope φ i j h M w) (hh : h ≠ 0) (s : Finset Y)
    (a b c d e f : Y → Freq)
    (hi : ∀ x y, a x = a y → b x = b y → c x = c y → d x = d y → x = y) :
    Difference s (fun t v => rawCov φ W t (a v) (b v) * rawCov φ W t (c v) (d v) *
      rawCov φ W t (e v) (f v)) i j (((2+M)*|h|)*(∑' k, w k)^2) := by
  have hm := zero_lt_one.trans_le p.large
  refine supported p.regular p.pos a c (by positivity) ?_ ?_
  · intro v
    exact product_step p.large (p.diff W _ _).1 (p.diff W _ _).1 (p.diff W _ _).2
      (p.right W _ _) (p.left W _ _) (p.right W _ _)
      ((raw_bound _ _ _ _ _).trans (spectrum_range _ _).2)
  have he (v : Y) (hn :
      rawCov φ W i (a v) (b v)*rawCov φ W i (c v) (d v)*rawCov φ W i (e v) (f v) -
      rawCov φ W j (a v) (b v)*rawCov φ W j (c v) (d v)*rawCov φ W j (e v) (f v) ≠ 0) :
      a v + b v = 0 ∧ c v + d v = 0 := by
    constructor
    · by_contra ht
      simp only [raw_zero φ W i _ _ ht,raw_zero φ W j _ _ ht,zero_mul,sub_zero,ne_eq,not_true_eq_false] at hn
    · by_contra ht
      simp only [raw_zero φ W i _ _ ht,raw_zero φ W j _ _ ht,mul_zero,zero_mul,sub_zero,ne_eq,not_true_eq_false] at hn
  intro x y hx hy ha hc
  obtain ⟨hb,hd⟩ := he x hx
  rw [ha] at hb
  rw [hc] at hd
  exact hi x y ha (add_left_cancel (hb.trans (he y hy).1.symm))
    hc (add_left_cancel (hd.trans (he y hy).2.symm))

end Wick

end Critical.Trajectory.FirstContact.Outer
