import Critical.ClockProfileShift

/-! Subarcs before the two endpoint estimates are available. -/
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


structure Trim (r : v.Retained) (G : KineticMatrix) (i C D N K δ : ℝ) where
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
  join : ∀ j < n, index (j+1) = index j ∨
    index (j+1) = index j+1 ∧ time (j+1) = r.logRadius (index j+1)

namespace Trim
variable (p : Trim r G i C D N K δ)

def Contracts : Prop :=
  ∀ j < p.n, ∀ t ∈ Icc (p.time j) (p.time (j+1)),
    Connected i C (B r (p.index j) G t) (T r (p.index j) G t/B r (p.index j) G t)
      (Profile.price (B r (p.index j) G t) p.ω p.l p.u t)
      (J r (p.index j) G t) (α r (p.index j) G t) (U r (p.index j) G t)

def Full : Prop :=
  ∀ j < p.n, ∀ t ∈ Icc (p.time j) (p.time (j+1)),
    Profile.Fits i C (B r (p.index j) G t) (T r (p.index j) G t/B r (p.index j) G t)
      (Profile.price (B r (p.index j) G t) p.ω p.l p.u t)
      (J r (p.index j) G t) (α r (p.index j) G t) (U r (p.index j) G t) (P r (p.index j) G t)

theorem limits {j : ℕ} (hj : j < p.n) {t : ℝ} (ht : t ∈ Icc (p.time j) (p.time (j+1))) :
    t ∈ Icc p.l p.u := by
  have he : 0 ≤ δ*Real.log N :=
    mul_nonneg p.power.le (Real.log_nonneg (p.unit.trans p.large))
  have hl := nonneg_of_mul_nonneg_right (he.trans p.before) p.rate
  have hu := nonneg_of_mul_nonneg_right (he.trans p.after) p.rate
  exact ⟨(sub_nonneg.mp hl).trans ((p.ordered (Nat.zero_le j)).trans ht.1),
    ht.2.trans ((p.ordered (Nat.succ_le_of_lt hj)).trans (sub_nonneg.mp hu))⟩

theorem subarc {j : ℕ} {t : ℝ} (ht : t ∈ Icc (p.time j) (p.time (j+1))) :
    t ∈ Icc (r.logRadius (p.index j)) (r.logRadius (p.index j+1)) :=
  ⟨(p.lo j).trans ht.1,ht.2.trans (p.hi j)⟩

theorem jump (h : Segments.Changes (r := r) (G := G) (N := N)) (j : ℕ) (hj : j < p.n) :
    bJump r G p.index p.time j ≤ 1/N^4 ∧ tJump r G p.index p.time j ≤ 1/N^4 := by
  rw [bJump,tJump]
  rcases p.join j hj with h'|⟨he,ht⟩
  · rw [h',sub_self,sub_self,abs_zero]
    constructor <;> positivity
  · have hh := p.prior (j+1)
    rw [he] at hh
    rw [he,ht]
    exact h _ hh


theorem low (j : ℕ) :
    p.time j ∈ Icc (r.logRadius (p.index j)) (r.logRadius (p.index j+1)) :=
  p.subarc (left_mem_Icc.mpr (p.ordered (Nat.le_succ j)))

def Mounted (c : ℝ) : Prop :=
  ∀ j, ∀ i k, |shift r (p.index j) (p.time j) i k| ≤ 2/c^12

def Bill : Prop :=
  (∑ j ∈ Finset.range p.n, bill r G p.n p.index p.time i D N j) ≤ K*N^(-δ)

def Small : Prop :=
  |value r G p.n p.index p.time 0| ≤ C/N

theorem paid {c : ℝ} (hc : 1000000 ≤ c) (hn : N = c^16) (hd : δ ≤ 1/2) (hu : 8 ≤ C)
    (h : Segments.Changes (r := r) (G := G) (N := N)) (he : p.Mounted c) : p.Bill := by
  refine bills p.ctrl (hu.trans p.major) hd (by linarith only [hc]) hn p.positive p.count ?_
    (fun j hj => (p.jump h j hj).1) (fun j hj => (p.jump h j hj).2)
  intro j hj
  rw [endsFee_sides r G p.index p.time j hj]
  exact (shift_bound p.jacobian p.cube (he j) (shift_square hc).1).1

theorem small_start {c : ℝ} (hc : 1000000 ≤ c) (hn : N = c^16) (hC : 256 ≤ C)
    (hG : matrixCube G (1/c^8)) (he : p.Mounted c)
    (ht : |(shift r (p.index 0) (p.time 0)).trace| ≤ 512/N) : p.Small := by
  rw [Small,value,if_pos (Or.inl rfl)]
  subst N
  exact (shift_initial hc p.jacobian p.cube hG (he 0) ht).trans
    (div_le_div_of_nonneg_right hC (by positivity))

def scheme (hs : p.Small) (hb : p.Bill) (hf : p.Full) :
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
  start := hs
  paid := hb
  fit := hf

end Trim

end Critical.TwoLoop.Physical
