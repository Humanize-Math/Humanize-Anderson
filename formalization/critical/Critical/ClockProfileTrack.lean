import Critical.ClockProfileBranch
import Critical.ClockProfileRun

/-! An actual sequence of subarcs. The charges involve only the unnormalised
Fourier measurements on their two sides, including the end corrections. -/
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




variable {r j} {G : KineticMatrix} {i C N K δ l u ω a d : ℝ}

namespace Prices
variable (p : Prices r j G i C N l u ω a d)

def read (t : ℝ) (ht : t ∈ Icc a d) : Profile.Reading C N :=
  ⟨B r j G t,T r j G t,p.pos t ht,p.bound t ht,p.kin t ht,p.inv t ht⟩

def loRead := p.read a (left_mem_Icc.mpr p.order)
def hiRead := p.read d (right_mem_Icc.mpr p.order)

variable [IsProbabilityMeasure μ]

def piece := p.branch.choose

theorem piece_B {t : ℝ} (ht : t ∈ Icc a d) : p.piece.B t = B r j G t :=
  p.branch.choose_spec.1 ht

theorem piece_inv {t : ℝ} (ht : t ∈ Icc a d) : 1/p.piece.B t ≤ C*N := by
  rw [p.piece_B ht]
  exact p.inv t ht

theorem piece_read {t : ℝ} (ht : t ∈ Icc a d) (he : 1/p.piece.B t ≤ C*N) :
    p.piece.read t ht he = p.read t ht := by
  unfold Profile.Branch.read read
  congr 1
  · exact p.piece_B ht
  · exact p.branch.choose_spec.2 ht

end Prices

structure Track (r : v.Retained) (G : KineticMatrix) (i C N K δ : ℝ) where
  ctrl : Profile.Control i C N K
  n : ℕ
  positive : 0 < n
  l : ℝ
  u : ℝ
  ω : ℝ
  rate : 0 < ω
  time : ℕ → ℝ
  before : δ*Real.log N ≤ ω*(time 0-l)
  after : δ*Real.log N ≤ ω*(u-time n)
  index : ℕ → ℕ
  part : ∀ j, Prices r (index j) G i C N l u ω (time j) (time (j+1))
  node : ℕ → Profile.Reading C N
  budget : (∑ j ∈ Finset.range n,
    ((part j).loRead.fee (node j) i + (node (j+1)).fee (part j).hiRead i)) ≤ K*N^(-δ)

namespace Track
variable [IsProbabilityMeasure μ] (p : Track r G i C N K δ)

def schedule : Profile.Schedule i C N K δ where
  ctrl := p.ctrl
  n := p.n
  positive := p.positive
  l := p.l
  r := p.u
  ω := p.ω
  rate := p.rate
  time := p.time
  before := p.before
  after := p.after
  part j := (p.part j).piece
  node := p.node
  left j := (p.part j).piece_inv (left_mem_Icc.mpr (p.part j).order)
  right j := (p.part j).piece_inv (right_mem_Icc.mpr (p.part j).order)
  budget := by
    simp only [Prices.piece_read]
    exact p.budget

def run := p.schedule.run

def observations : p.run.Observations K N δ := p.schedule.observations

end Track
end Critical.TwoLoop.Physical
