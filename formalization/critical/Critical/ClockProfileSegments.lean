import Critical.ClockProfileAmount

/-! Build a stopped physical scheme from projected estimates on the actual finite interfaces. -/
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



variable {n : ℕ} {index : ℕ → ℕ} {time : ℕ → ℝ}


structure Segments (r : v.Retained) (G : KineticMatrix) (i C D N K δ : ℝ) where
  ctrl : Profile.Control i D N K
  small : K*N^(-δ) ≤ 1
  unit : 1 ≤ C
  major : C ≤ D
  large : C ≤ N
  reserve : C*Profile.allowance i C ≤ D
  jacobian : 0 < Real.sqrt G.det
  n : ℕ
  positive : 0 < n
  l : ℝ
  u : ℝ
  ω : ℝ
  rate : 0 < ω
  time : ℕ → ℝ
  ordered : Monotone time
  before : δ*Real.log N ≤ ω*(time 0-l)
  after : δ*Real.log N ≤ ω*(u-time n)
  power : 0 < δ
  length : time n-time 0 ≤ 4*N
  index : ℕ → ℕ
  prior : ∀ j, index j ≤ r.k
  frozen : ∀ j, n ≤ j → index j = index (n-1) ∧ time j = time n
  lo : ∀ j, r.logRadius (index j) ≤ time j
  hi : ∀ j, time (j+1) ≤ r.logRadius (index j+1)
  cutoff : δ ≤ 1
  cube : matrixCube G (1/8)
  count : (n:ℝ) ≤ D*N
  sides : ∀ j, (j = 0 ∨ j = n) → ∀ l k, |shift r (index j) (time j) l k| ≤ C/9/N
  join : ∀ j < n, index (j+1) = index j ∨
    index (j+1) = index j+1 ∧ time (j+1) = r.logRadius (index j+1)
  fit : ∀ j < n, ∀ t ∈ Icc (time j) (time (j+1)),
    Profile.Fits i C (B r (index j) G t) (T r (index j) G t/B r (index j) G t)
      (Profile.price (B r (index j) G t) ω l u t)
      (J r (index j) G t) (α r (index j) G t) (U r (index j) G t) (P r (index j) G t)

namespace Segments
variable (p : Segments r G i C D N K δ)

theorem sides_at (j : ℕ) (hj : j = 0 ∨ p.n ≤ j) :
    ∀ l k, |shift r (p.index j) (p.time j) l k| ≤ C/9/N := by
  rcases hj with h|h
  · exact p.sides j (Or.inl h)
  · rw [(p.frozen j h).1,(p.frozen j h).2,← (p.frozen p.n le_rfl).1]
    exact p.sides p.n (Or.inr rfl)

include p in
theorem cubic_scale : C/9/N ≤ 1/64 := by
  have hc := zero_lt_one.trans_le p.unit
  have hn := hc.trans_le p.large
  have hD : 2*C ≤ D := by
    refine le_trans ?_ p.reserve
    unfold Profile.allowance
    conv_lhs => rw [mul_comm 2 C]
    exact mul_le_mul_of_nonneg_left
      ((show 2 ≤ 2*C by linarith only [p.unit]).trans (le_add_of_nonneg_right (show 0 ≤ C^2*((i^2+2*C)*4+4) by positivity))) hc.le
  apply (div_le_iff₀ hn).mpr
  linarith only [p.ctrl.large,pow_le_pow_left₀ (by positivity) hD 2,
    mul_le_mul_of_nonneg_left p.unit hc.le,hc]

theorem start : |value r G p.n p.index p.time 0| ≤ C/N := by
  rw [value,if_pos (Or.inl rfl)]
  refine (shift_bound p.jacobian p.cube (p.sides 0 (Or.inl rfl)) p.cubic_scale).2.trans_eq ?_
  ring

def Changes : Prop :=
  ∀ j < r.k, let u := r.logRadius (j+1)
    |B r (j+1) G u-B r j G u| ≤ 1/N^4 ∧ |T r (j+1) G u-T r j G u| ≤ 1/N^4

theorem jump (h : Changes (r := r) (G := G) (N := N)) (j : ℕ) (hj : j < p.n) :
    bJump r G p.index p.time j ≤ 1/N^4 ∧ tJump r G p.index p.time j ≤ 1/N^4 := by
  rw [bJump,tJump]
  rcases p.join j hj with h'|⟨he,ht⟩
  · rw [h',sub_self,sub_self,abs_zero]
    constructor <;> positivity
  · have hh := p.prior (j+1)
    rw [he] at hh
    rw [he,ht]
    exact h _ hh

theorem paid (h : Changes (r := r) (G := G) (N := N)) :
    (∑ j ∈ Finset.range p.n, bill r G p.n p.index p.time i D N j) ≤ K*N^(-δ) := by
  refine fees p.ctrl p.unit p.major p.cutoff p.positive p.count ?_
    (fun j hj => (p.jump h j hj).1) (fun j hj => (p.jump h j hj).2)
  intro j hj
  rw [endsFee_sides r G p.index p.time j hj]
  exact (shift_bound p.jacobian p.cube (p.sides_at j hj) p.cubic_scale).1

def scheme (h : Changes (r := r) (G := G) (N := N)) :
    Scheme r G i C D N K δ where
  ctrl := p.ctrl
  small := p.small
  unit := p.unit
  major := p.major
  large := p.large
  reserve := p.reserve
  jacobian := p.jacobian
  n := p.n
  positive := p.positive
  l := p.l
  u := p.u
  ω := p.ω
  rate := p.rate
  time := p.time
  ordered := p.ordered
  before := p.before
  after := p.after
  power := p.power
  length := p.length
  index := p.index
  prior := p.prior
  frozen := p.frozen
  lo := p.lo
  hi := p.hi
  start := p.start
  paid := p.paid h
  fit := p.fit

end Segments

end Critical.TwoLoop.Physical
