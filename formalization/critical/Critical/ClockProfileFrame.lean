import Critical.ClockProfileThermal

/-! Physical frame and its three separate contractions. -/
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


structure Frame (r : v.Retained) (G : KineticMatrix) (i C D N K δ : ℝ) where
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

namespace Frame
variable (p : Frame r G i C D N K δ)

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

def segments (h : p.Full) : Segments r G i C D N K δ :=
  ⟨p.ctrl,p.small,p.unit,p.major,p.large,p.reserve,p.jacobian,p.n,p.positive,p.l,p.u,
    p.ω,p.rate,p.time,p.ordered,p.before,p.after,p.power,p.length,p.index,p.prior,
    p.frozen,p.lo,p.hi,p.cutoff,p.cube,p.count,p.sides,p.join,h⟩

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

end Frame
end Critical.TwoLoop.Physical
