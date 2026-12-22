import Critical.JointResidualGeometry

/-! No union over the continuum of observation radii is taken.
This estimate sums the finite set of increments for fixed data. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set

variable {j : ℕ} {x : ℝ} (s : PointCut a j x)

structure Charges (s : PointCut a j x)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (u v : UnitTorus) (z d : ℝ) : Prop where
  start : (supply P).real {ω | z/8 < |s.initialDiff u v W φ ω|} ≤
    4*Real.exp (-(2*d*a.i.length*z^2))
  arc : ∀ i ∈ Finset.Ico s.first (j+1),
    (supply P).real {ω | z/16*fraction j i < |s.flow P u v i ω|} ≤
      4*Real.exp (-(2*d*a.i.length*z^2))
  insert : ∀ i ∈ Finset.Ico s.first j,
    (supply P).real {ω | z/16*fraction j i < |jump P u v a x i ω|} ≤
      4*Real.exp (-(2*d*a.i.length*z^2))

namespace Charges

variable {s : PointCut a j x} {d z : ℝ} {u v : UnitTorus}

theorem paid (h : Charges s W φ u v z d) (hz : 0 < z)
    (hn : 1 ≤ a.i.length) (hj : j ≤ a.r.k) (hx : x ∈ a.r.arc j) :
    (supply P).real {ω | z/4 < |s.residual W φ u v ω|} ≤
      (4+8*countFactor q)*(1+Real.log a.i.length)*Real.exp (-(2*d*a.i.length*z^2)) := by
  let I := Finset.Ico s.first (j+1)
  let F (i : ℕ) := s.increment P u v i
  let E := Real.exp (-(2*d*a.i.length*z^2))
  have he : 0 ≤ E := (Real.exp_pos _).le
  have hi (i : ℕ) (hi : i ∈ I) :
      (supply P).real {ω | z/8*fraction j i < |F i ω|} ≤ 8*E := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
    have hu' := Nat.le_of_lt_succ hu
    have hc := h.arc i hi
    rcases hu'.eq_or_lt with rfl|hu'
    · have hpos := fraction_pos (le_refl i)
      refine (measureReal_mono ?_).trans (hc.trans
        (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 8) he))
      intro ω hω
      change z/8*fraction i i < |s.increment P u v i ω| at hω
      rw [increment,if_pos rfl,add_zero] at hω
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hpos.le) hω
    · have heq : F i = fun ω => s.flow P u v i ω + jump P u v a x i ω := by
        funext ω
        unfold F
        rw [increment,if_neg hu'.ne]
      rw [heq,show z/8*fraction j i = z/16*fraction j i + z/16*fraction j i by ring]
      exact (measureReal_abs_add_gt_le _ _ _ _).trans ((add_le_add hc
        (h.insert i (Finset.mem_Ico.mpr ⟨hl,hu'⟩))).trans_eq (by unfold E; ring))
  have hsum := measureReal_finset_sum_abs_gt_le I F (fun i => z/8*fraction j i) (8*E) hi
  rw [← Finset.mul_sum] at hsum
  have hb : z/8 + z/8*(∑ i ∈ I, fraction j i) ≤ z/4 := by
    have hh := mul_le_of_le_one_right (by positivity : 0 ≤ z/8) (fraction_sum s.index_le)
    unfold I
    linarith only [hh]
  refine (measureReal_mono ?_).trans
    ((measureReal_abs_add_gt_le (s.initialDiff u v W φ) (fun ω => ∑ i ∈ I, F i ω) _ _).trans
      ((add_le_add h.start hsum).trans ?_))
  · intro ω hω
    change z/4 < |s.residual W φ u v ω| at hω
    rw [s.decomposition] at hω
    exact hb.trans_lt hω
  · have hh := s.suffix hn hj hx
    change 4*E + (I.card:ℝ)*(8*E) ≤ _*E
    rw [show 4*E + (I.card:ℝ)*(8*E) = (4+8*(I.card:ℝ))*E by ring]
    refine mul_le_mul_of_nonneg_right ?_ he
    unfold I
    linarith only [hh,Real.log_nonneg hn]

end Charges
end PointCut
end Critical.Shield.Method

