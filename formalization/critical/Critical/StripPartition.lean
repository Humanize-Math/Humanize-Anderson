import Critical.StripMean
import Critical.StripChord

/-! Build the partition used for the clock comparison from the
trajectory. Every coordinate uses the same reset times and anchors. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ}


namespace StripChain
open Chart Lifts Modes
variable [CompleteSpace E] (p : StripChain E a b) (π : E →L[ℝ] MatrixData)
    (x : E) {K N δ c d : ℝ}

structure Budget (K N δ c : ℝ) : Prop where
  length : b-a ≤ 4*N
  count : (p.n:ℝ) ≤ K*N^5
  speed : p.Speed π x (moveCost K N δ)
  rate : 0 < c

variable {p π x}

def Budget.partition (h : p.Budget π x K N δ c) : Partition K N δ c where
  n := p.n
  θ j := p.time (j+1) - p.time j
  length := by rw [Finset.sum_range_sub,p.start,p.stop]; exact h.length
  count := h.count
  nonneg j _ := sub_nonneg.mpr (p.le j)
  anchor j := π (p.node x j)
  speed j hj := by
    apply Secant.chord
    have hh := p.anchor π x h.speed hj (right_mem_Icc.mpr (p.le j))
    rwa [p.right,dist_eq_norm,mul_comm] at hh
  rate := h.rate

def Records (p : StripChain E a b) (π : E →L[ℝ] MatrixData) (x : E)
    (K N δ c d y₀ y₁ : ℝ) : Prop :=
  ∃ z w u : ℕ → ℝ, z 0 = y₀ ∧ z p.n = y₁ ∧ p.Travels x z w (fieldCost K N c) ∧
    (∀ j < p.n, |u j-w j| ≤ fieldCost K N c) ∧
    ∀ j < p.n, |z (j+1)-u j| ≤ sensitivity K N δ d * ‖π (p.node x (j+1))-π (p.node x j)‖

variable {y₀ y₁ : ℝ}

theorem Records.track (h : p.Records π x K N δ c d y₀ y₁) (hb : p.Budget π x K N δ c) :
    hb.partition.Track y₀ y₁ d := by
  obtain ⟨z,w,u,h₀,h₁,hf,hj,hg⟩ := h
  refine Partition.of_changes (z := z) (u := u) (w := w) h₀ h₁ ?_ hj hg
  intro j hj
  rw [mul_comm]
  exact hf.bound j hj

/-- The order here is increasing physical length, opposite to the
direction of integration. -/
theorem Budget.readings (hb : p.Budget π x K N δ c) {G H U V : KineticMatrix}
    (hy : p.Records π x K N δ c 1 y₁ y₀)
    (h : ∀ i j, i ≤ j → |U i j-G i j| ≤ K/N ∧ |V i j-H i j| ≤ K/N ∧
      p.Records π x K N δ c N (V i j) (U i j)) :
    hb.partition.Readings G H y₀ y₁ := by
  refine ⟨(hy.track hb).swap,U,V,?_⟩
  intro i j hij
  obtain ⟨hu,hv,hr⟩ := h i j hij
  exact ⟨hu,hv,(hr.track hb).swap⟩

end StripChain
end Critical.Trajectory
