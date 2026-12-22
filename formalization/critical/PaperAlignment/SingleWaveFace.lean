import PaperAlignment.SingleWaveRecorded

/-! Part II, §19. Stop the original grid at the any face covering the
radius d². Prove strict separation from the left endpoint and keep the
evolution up to this face on the original sample space. -/
noncomputable section
namespace Critical.Readout.LocalPlan.Wave
open PAM4D FixedMass MeasureTheory Modes Seed Filter Shield.Method
open scoped FixedMass NNReal
local instance singleWaveFaceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 670000

variable {c τ : ℝ} {d : LocalPlan c} (e : d.Wave)
    {q : Plan d.s.β} {j : ℕ} (r : Mesh q.setup (scale j) τ)

theorem face {m : ℕ} (hm : m < r.k) (hl : r.t m ≤ (d.s.r j)^2)
    (hs : e.scheme.r j = d.s.r j) (u : SectionAt r)
    (hs' : u.s = (2*d.s.β)*scale j) : m < u.k := by
  let x := -(2*d.s.β)*scale j
  have hu : 2*r.t m ≤ (Real.exp x)^2 := by
    have hh := e.scheme.sep j
    rw [hs] at hh
    exact (mul_le_mul_of_nonneg_left hl (by norm_num)).trans hh
  by_contra! h
  have hb : (Real.exp x)^2 ≤ (1+10*q.δ/2)*r.t u.k := by
    have hh := u.after
    rw [RealAxis.HeatSymbol.time,hs',←neg_mul] at hh
    exact hh
  have hd := hb.trans (mul_le_mul_of_nonneg_left (r.increasing h hm.le)
    (by have := q.pos; positivity))
  exact (not_lt.mpr (hu.trans hd)) (mul_lt_mul_of_pos_right
    (by linarith only [q.small]) (r.pos m))

theorem face_time (u : SectionAt r) (hs : u.s = (2*d.s.β)*scale j) :
    r.t u.k ≤ (e.scheme.d j)^2 ∧ (e.scheme.d j)^2 ≤ (1+10*q.δ/2)*r.t u.k := by
  have he : RealAxis.HeatSymbol.time u.s = (e.scheme.d j)^2 := by
    rw [RealAxis.HeatSymbol.time,hs,←neg_mul]
    rfl
  exact ⟨u.before.trans_eq he,he.ge.trans u.after⟩

end Critical.Readout.LocalPlan.Wave
