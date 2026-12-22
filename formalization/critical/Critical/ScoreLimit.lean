import Critical.ScoreSpot
import FixedMass.RareRayleighCompactChoice

/-! A sequence of failed tests cannot retain both families of
observations. The bounded microscopic branch is included. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {ω : Space Ω} {α : ℝ}

namespace Spot
variable {a : ℕ → Spot W φ q L B} {J H D : ℝ} {hb : 0 ≤ D} {d : Direct.List}

structure Readings (a : ℕ → Spot W φ q L B) (J : ℝ) where
  γ : ℝ
  delay : 0 < γ
  phase : Tendsto (fun n => (a n).v.phase) atTop (𝓝 γ)
  l : Direct.List
  α : ℝ
  pos : 0 < α
  c : ℝ
  nonnegative : 0 ≤ c
  upper : c ≤ J
  marked : ∀ i, Tendsto (fun p : ℕ × ℕ => (a p.2).marks pos (l.probe i).asLp p.1)
    rareIteratedLimit (𝓝 (c*‖(l.probe i).asLp‖^2))
  light : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ p in rareIteratedLimit,
    (a p.2).observation pos (l.probe i).asLp p.1 ≤ ε


variable {p : ∀ n, Ray (a n).w (4/3*(10*q.setup.δ))} {e : EuclideanRealL2}

theorem Readings.norm (r : Readings a J) (h : Rays p e)
    (hj : Tendsto (fun n => (a n).v.j) atTop atTop) : 1 ≤ J*‖e‖^2 := by
  let x := history (a := a) hj r.delay r.phase
  have hm (i) : x.Marks r.pos.le (r.l.probe i).asLp r.c := by
    unfold History.Marks
    refine (r.marked i).congr' (.of_forall fun l => ?_)
    exact (actual_mark (a l.2).h (a l.2).path (l.1+1) r.pos _).symm
  have hl (i) : x.Light r.pos.le (r.l.probe i).asLp := by
    intro ε hε
    filter_upwards [r.light i ε hε] with l he
    exact (actual_cost (a l.2).h (a l.2).path (l.1+1) r.pos _).le.trans he
  have he := History.recover (x := x) h (mul_pos (by norm_num) q.setup.pos)
    r.l r.pos.le r.nonnegative hm hl
  exact he.symm.le.trans (mul_le_mul_of_nonneg_right r.upper (sq_nonneg _))

theorem both (h : Rays p e) (hJ : 1 ≤ J)
    (hr : Tendsto (fun n => (a n).v.j) atTop atTop → Nonempty (Readings a J)) :
    1 ≤ J*‖e‖^2 := by
  by_cases hk : ∃ k : ℕ, ∃ᶠ n in atTop, (a n).v.j ≤ k
  · obtain ⟨k,hk⟩ := hk
    obtain ⟨ρ,hρ,hk⟩ := extraction_of_frequently_atTop hk
    have hu := (h.sub hρ).unit (.of_forall fun n => (a (ρ n)).microscopic (hk n) (p (ρ n)))
    rw [hu,one_pow,mul_one]; exact hJ
  · have hj : Tendsto (fun n => (a n).v.j) atTop atTop := by
      refine tendsto_atTop.mpr fun k => ?_
      filter_upwards [not_frequently.mp (fun h => hk ⟨k,h⟩)] with n hn
      exact (lt_of_not_ge hn).le
    exact (Classical.choice (hr hj)).norm h hj

end Spot
end Critical.Shield.Alarm.Selection

