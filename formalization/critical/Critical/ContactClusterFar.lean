import Critical.ContactClusterSplit

/-! Ordered cumulants with a long argument or two separated groups. -/
noncomputable section
namespace Critical.Shield.Method.Cluster
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm Set Function
open scoped FixedMass NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {Q : Measure Z} [IsProbabilityMeasure Q]
  {j : ℕ} {w c A B R d : ℝ} {x y : I → UnitTorus} {T : Z → Tape j} {F : I → Tape j → ℂ}


structure Slots (F : I → Tape j → ℂ) (x y : I → UnitTorus) (w d B c : ℝ) : Prop where
  meas : ∀ i, Measurable (F i)
  size : ∀ i z, ‖F i z‖ ≤ B * Real.exp (-(c*(dist (x i) (y i)/w)))
  near : ∀ {R : ℝ}, d ≤ R → ∀ i z t, matchOn j z t (x i) R →
    ‖F i z - F i t‖ ≤ B * Real.exp (-(c*(R/w)))

namespace Slots

variable (f : Slots F x y w d B c)

omit [Fintype I] in
include f in
theorem bound (hw : 0 < w) (hc : 0 < c) (hB : 0 ≤ B) (i : I) (z : Tape j) :
    ‖F i z‖ ≤ B := (f.size i z).trans (mul_le_of_le_one_right hB
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))

def span (I : Type) [Fintype I] := (4*((Fintype.card I:ℝ)+1)+2)*2

theorem span_pos (I : Type) [Fintype I] : 0 < span I := by unfold span; positivity

include f in
theorem far (hw : 0 < w) (hc : 0 < c) (hB : 0 ≤ B) (hr : 0 < R)
    (hd : d ≤ R) (hs : SpatialSplit Q T d) (ht : Measurable T)
    (a b : I) (u v : Bool) (hf : span I * R ≤
      dist (if u then x a else y a) (if v then x b else y b)) :
    ‖uvOrderedCumulant Q (fun i z => F i (T z))‖ ≤
      cost I * B^(Fintype.card I) * Real.exp (-(c*(R/w))) := by
  have he : Real.exp (-(c*(R/w))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rw [span,mul_assoc] at hf
  rcases long_argument_or_exists_separated_split_of_far_endpoints x y a b u v
    (by positivity : 0 < 2*R) hf with ⟨i,hi⟩|⟨L,hL,hb,hl⟩
  · apply single hB (Real.exp_pos _).le (fun i => (f.meas i).comp ht)
      (fun i z => f.bound hw hc hB i (T z)) i
    intro z
    refine (f.size i (T z)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB)
    exact neg_le_neg (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by linarith only [hr,hi]) hw.le) hc.le)
  · exact separated hB (Real.exp_pos _).le he hr hd hs ht f.meas (f.bound hw hc hB)
      (f.near hd) L ⟨a,hL⟩ ⟨b,hb⟩ fun i hi k hk => by linarith only [hl i hi k hk]

end Slots
end Critical.Shield.Method.Cluster
