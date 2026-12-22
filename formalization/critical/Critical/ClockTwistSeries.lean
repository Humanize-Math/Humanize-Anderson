import Critical.ClockTwistObserved

/-! A pointwise three-slot remainder controls each joined derivative after summation. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 190000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}






open Quadrature

namespace Triple

variable {G : KineticMatrix} {F : Grid 4 → ℝ} {t d b X w η a : ℝ}

theorem even_sum (r : Rule G t d) :
    Summable (gauss G t (1/2)) ∧ wt G t * (∑' l, gauss G t (1/2) l) ≤ 68 := by
  have hh : Rule G (t/2) d := ⟨r.positive,r.cube,r.symm,half_pos r.time,r.step,r.small,
    by linarith only [r.window,r.time]⟩
  have he : gauss G t (1/2) = gauss G (t/2) 1 := by
    funext l
    unfold gauss arg
    congr 1
    ring
  rw [he]
  refine ⟨hh.ordinary.summable,?_⟩
  rw [show wt G t = 4*wt G (t/2) by unfold wt; ring,mul_assoc]
  linarith only [Twist.lattice_bound hh]

def Remainder (G : KineticMatrix) (t b : ℝ) (F : Grid 4 → ℝ)
    (x y : Grid 4) (a w η : ℝ) : Prop :=
  ∀ l, gauss G t (1/2) l * |w*b*(F l-Twist.model G t x y a l)| ≤ η

theorem Remainder.price {x y : Grid 4} (r : Rule G t d)
    (hh : testSum G t b F X) (ha : |a| ≤ 2) (hw : |w| ≤ 1) (hη : 0 ≤ η)
    (h : Remainder G t b F x y a w η) :
    |w*(X-b*κ*Twist.target G t x y a)| ≤ 272*η+1600000*|b| *d*arg G t x := by
  let L := Twist.model G t x y a
  let M := wt G t * (∑' l, gauss G t 1 l * L l)
  have he := Twist.trees r x y ha
  have hp := mul_pos (sq_pos_of_pos r.time) r.positive
  have ht : 0 < wt G t := hp
  have hm : testSum G t b L (4*b*M) := by
    rw [show 4*b*M = 4*b*wt G t*(∑' l, gauss G t 1 l * L l) by unfold M; ring]
    exact he.summable.hasSum.mul_left _
  have hx : |w*(X-4*b*M)| ≤ 272*η := by
    have hu := (show HasSum _ _ from hh.sub hm).mul_left w
    have hg := even_sum r
    have hv (l) : |w*(4*b*wt G t*(gauss G t 1 l*(F l-L l)))| ≤
        (4*η*wt G t)*gauss G t (1/2) l := by
      have hh : gauss G t 1 l = gauss G t (1/2) l * gauss G t (1/2) l := by
        rw [gauss,gauss,← Real.exp_add]
        congr 1
        ring
      rw [hh,show w*(4*b*wt G t*(gauss G t (1/2) l*gauss G t (1/2) l*(F l-L l))) =
        (4*wt G t*gauss G t (1/2) l)*(gauss G t (1/2) l*(w*b*(F l-L l))) by ring,
        abs_mul,abs_mul (gauss _ _ _ _),
        abs_of_pos (show 0 < gauss G t (1/2) l from Real.exp_pos _),
        abs_of_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) ht)
          (show 0 < gauss G t (1/2) l from Real.exp_pos _))]
      exact (mul_le_mul_of_nonneg_left (h l)
        (mul_nonneg (by positivity) (show 0 ≤ gauss G t (1/2) l from (Real.exp_pos _).le))).trans_eq (by ring)
    rw [← hu.tsum_eq,← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hu.summable.norm).trans
      ((hu.summable.norm.tsum_le_tsum (fun l => by rw [Real.norm_eq_abs]; exact hv l) (hg.1.mul_left (4*η*wt G t))).trans ?_)
    rw [tsum_mul_left,mul_assoc]
    linarith only [mul_le_mul_of_nonneg_left hg.2 hη]
  have hy : |w*(4*b*M-b*κ*Twist.target G t x y a)| ≤ 1600000*|b| *d*arg G t x := by
    rw [show w*(4*b*M-b*κ*Twist.target G t x y a) =
      w*(4*b*(M-κ/4*Twist.target G t x y a)) by ring,abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) hw).trans
    rw [abs_mul,abs_mul (4:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact (mul_le_mul_of_nonneg_left he.error (by positivity : 0 ≤ 4*|b|)).trans_eq (by ring)
  rw [show w*(X-b*κ*Twist.target G t x y a) = w*(X-4*b*M)+w*(4*b*M-b*κ*Twist.target G t x y a) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

end Triple
end Critical.TwoLoop.Physical.Character
