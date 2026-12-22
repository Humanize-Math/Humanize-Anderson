import Critical.ClockProfileTrack
import Critical.ClockProfileTravel

/-! Physical subarcs and their measurements. The kinetic projection is
estimated only at the start. All other occurrences are evaluated on
the actual instantaneous operator. -/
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


/-- The determinant correction is used only at the two ends. -/
def terminal (r : v.Retained) (j : ℕ) (G : KineticMatrix) (t : ℝ) :=
  (Real.sqrt (G+matrix (fun k => M r j k t)).det / Real.sqrt G.det - 1)/2

def value (r : v.Retained) (G : KineticMatrix) (n : ℕ)
    (index : ℕ → ℕ) (time : ℕ → ℝ) (j : ℕ) :=
  if j = 0 ∨ n ≤ j then terminal r (index j) G (time j)
  else T r (index j) G (time j)

def cost (i D N b z b' z' : ℝ) := ((D*N)^2*|b-b'| + D*N*|z-z'|)/(4*i)

def bill (r : v.Retained) (G : KineticMatrix) (n : ℕ)
    (index : ℕ → ℕ) (time : ℕ → ℝ) (i D N : ℝ) (j : ℕ) :=
  cost i D N (B r (index j) G (time j)) (T r (index j) G (time j))
    (B r (index j) G (time j)) (value r G n index time j)
  + cost i D N (B r (index (j+1)) G (time (j+1))) (value r G n index time (j+1))
    (B r (index j) G (time (j+1))) (T r (index j) G (time (j+1)))

structure Scheme (r : v.Retained) (G : KineticMatrix) (i C D N K δ : ℝ) where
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
  start : |value r G n index time 0| ≤ C/N
  paid : (∑ j ∈ Finset.range n, bill r G n index time i D N j) ≤ K*N^(-δ)
  fit : ∀ j < n, ∀ t ∈ Icc (time j) (time (j+1)),
    Profile.Fits i C (B r (index j) G t) (T r (index j) G t/B r (index j) G t)
      (Profile.price (B r (index j) G t) ω l u t)
      (J r (index j) G t) (α r (index j) G t) (U r (index j) G t) (P r (index j) G t)

structure Regularity (r : v.Retained) (G : KineticMatrix) (C N : ℝ) : Prop where
  regular : ∀ j ≤ r.k, Valid r j
  bounds : ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    0 < B r j G t ∧ B r j G t ≤ C/N ∧ 1/B r j G t ≤ C*N

namespace Scheme
variable (s₀ : Scheme r G i C D N K δ)

def S := value r G s₀.n s₀.index s₀.time
def drift (j : ℕ) := T r (s₀.index j) G

theorem jump_cost :
    (∑ j ∈ Finset.range s₀.n, Profile.jump s₀.S s₀.time s₀.drift j) ≤ C/N := by
  have hc := zero_lt_one.trans_le s₀.unit
  have hd := hc.trans_le s₀.major
  have hn := hc.trans_le s₀.large
  have hi := s₀.ctrl.positive
  have h₀ (b z b' z' : ℝ) : D*N*|z-z'| ≤ 4*i*cost i D N b z b' z' := by
    unfold cost
    rw [mul_div_cancel₀ _ (by positivity : 4*i ≠ 0)]
    exact le_add_of_nonneg_left (by positivity)
  have he (j : ℕ) : D*N*Profile.jump s₀.S s₀.time s₀.drift j ≤
      4*i*bill r G s₀.n s₀.index s₀.time i D N j := by
    rw [Profile.jump,bill,mul_add,mul_add]
    exact add_le_add (h₀ _ _ _ _) (h₀ _ _ _ _)
  apply le_of_mul_le_mul_left _ (mul_pos hd hn)
  rw [Finset.mul_sum,mul_assoc,mul_div_cancel₀ _ hn.ne']
  refine (Finset.sum_le_sum (fun j _ => he j)).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_of_le_one_right (by positivity) (s₀.paid.trans s₀.small)).trans
    (by linarith only [s₀.ctrl.bound,mul_le_mul_of_nonneg_left s₀.unit hd.le,hi])

end Scheme
end Critical.TwoLoop.Physical
