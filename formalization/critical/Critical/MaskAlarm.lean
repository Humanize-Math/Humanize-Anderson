import Critical.MaskMethod

/-! Any nonzero amplitude forces a nearby *pre-insertion* test to
cross its threshold. The auxiliary field, including its exceptional
tail, drops out of this implication. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ) (a : RealAxis.HeatSymbol)

def alarm {Z : Type} [MeasurableSpace Z] (n : ℝ) (j : ℕ) (b : Sample Z)
    (z : UnitTorus) (ω : Z) :=
  let t := r.t (j+1)
  let w := Real.sqrt t
  ∃ y, dist y z ≤ 2*w ∧
    (m.H < (m.probes w).run b a t (m.C*n*w) ω y ∨
      Screen.rayleigh a (Screen.form (b.A ω)) t (testing (m.width.B*w) y) < 6*(10*s.δ))

theorem activated (j : ℕ) (b : Sample (Space Ω)) (ω : Space Ω)
    (z x : UnitTorus) (hx : dist x z ≤ Real.sqrt (r.t (j+1)))
    (h : m.amplitude W r a n j b ω x ≠ 0) : m.alarm r a n j b z ω := by
  let w := Real.sqrt (r.t (j+1))
  let v := m.probes w
  obtain ⟨y,hy,hF⟩ := (m.test r a n j b).active m.d (Real.sqrt_pos.mpr (r.pos _))
    (m.input W r n j) ω x h
  refine ⟨y,(dist_triangle y x z).trans ?_,?_⟩
  · rw [dist_comm y x,two_mul]
    exact add_le_add hy hx
  · rcases le_or_gt (v.run b a (r.t (j+1)) (m.C*n*w) ω y) m.H with he | he
    · exact Or.inr (lt_of_not_ge (fun hh => hF (Frozen.guarded_silent v b (r.pos (j+1))
        (m.width.B*w) (m.C*n*w) m.H
        (Frozen.above (mul_pos (by norm_num : (0:ℝ) < 10) s.pos) s.small a)
        (mul_pos (by norm_num : (0:ℝ) < 10) s.pos) m.pos ω y he hh)))
    · exact Or.inl he

theorem relaxed {Z : Type} [MeasurableSpace Z] {j : ℕ} {b : Sample Z}
    {ω : Z} {z : UnitTorus} (h : m.alarm r a n j b z ω) :
    let t := r.t (j+1)
    let w := Real.sqrt t
    ∃ y, dist y z ≤ 2*w ∧
      (m.H-2 ≤ (m.probes w).run b a t (m.C*n*w) ω y ∨
        Screen.rayleigh a (Screen.form (b.A ω)) t (testing (m.width.B*w) y) ≤ 7*(10*s.δ)) := by
  rcases h with ⟨y,hy,hu|hu⟩
  · exact ⟨y,hy,Or.inl ((sub_le_self _ (by norm_num : (0:ℝ) ≤ 2)).trans hu.le)⟩
  · exact ⟨y,hy,Or.inr (hu.le.trans (mul_le_mul_of_nonneg_right (by norm_num)
      (mul_nonneg (by norm_num) s.pos.le)))⟩

end Method
end Critical.Shield
