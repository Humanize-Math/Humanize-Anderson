import Critical.ClockProfilePropagation

/-! Recover the actual run, and identify its two exterior clocks as the
Jacobian-corrected determinant readings. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}



namespace Scheme
variable (p : Scheme r G i C D N K δ) (h : Regularity r G C N)


variable [IsProbabilityMeasure μ]

include h in
theorem node_bound (j : ℕ) :
    |p.S j| ≤ D*B r (p.index j) G (p.time j) := by
  obtain ⟨k,hk,he⟩ := p.node (k := j)
  have hn := (zero_lt_one.trans_le p.unit).trans_le p.large
  have ht := left_mem_Icc.mpr (p.ordered (Nat.le_succ j))
  obtain ⟨hb,_,hi⟩ := h.bounds _ (p.prior j) _ (p.slice j ht)
  have ha : 0 ≤ Profile.allowance i C := by
    have := zero_lt_one.trans_le p.unit
    unfold Profile.allowance
    positivity
  rw [← he]
  refine ((p.travel h).at_node hk).trans ((div_le_iff₀ hn).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hb).mp hi) ha,
    mul_le_mul_of_nonneg_right p.reserve (mul_pos hb hn).le]

def reading (j : ℕ) : Profile.Reading D N :=
  let ht := left_mem_Icc.mpr (p.ordered (Nat.le_succ j))
  let hp := p.layer h j
  ⟨B r (p.index j) G (p.time j),p.S j,hp.pos _ ht,hp.bound _ ht,p.node_bound h j,hp.inv _ ht⟩

def track : Track r G i D N K δ where
  ctrl := p.ctrl
  n := p.n
  positive := p.positive
  l := p.l
  u := p.u
  ω := p.ω
  rate := p.rate
  time := p.time
  before := p.before
  after := p.after
  index := p.index
  part := p.layer h
  node := p.reading h
  budget := p.paid

def run := (p.track h).run

def observations : (p.run h).Observations K N δ := (p.track h).observations

theorem measured (j : ℕ) (hj : j = 0 ∨ p.n ≤ j) :
    (p.run h).value j =
      Real.sqrt (G+matrix (fun k => M r (p.index j) k (p.time j))).det /
        (8*i * r.profile (p.index j) (p.time j)) := by
  have hi := p.ctrl.positive
  have hs := p.jacobian
  have hb : 0 < r.profile (p.index j) (p.time j) := by
    have h₀ : 0 < B r (p.index j) G (p.time j) := (p.reading h j).pos
    simpa only [zero_mul] using (lt_div_iff₀ hs).mp h₀
  change (p.reading h j).clock i = _
  rw [Profile.Reading.formula _ hi]
  change (1+2*value r G p.n p.index p.time j)/(8*i*B r (p.index j) G (p.time j)) = _
  rw [value,if_pos hj,terminal,B]
  field_simp
  ring

end Scheme
end Critical.TwoLoop.Physical
