import Critical.StripTip

/-! On every completed piece, and on the unfinished last piece,
freeze the measurement at the incoming anchor. Changes of scheme are
paid for before moving the measurement to the actual position. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ}


namespace StripChain
open Chart Lifts Modes
variable [CompleteSpace E] {p : StripChain E a b} {π : E →L[ℝ] MatrixData}
    {x : E} {K N δ c d : ℝ} {j : ℕ}


variable {F : ℕ → ℝ × E × E → ℝ} {U : ℕ → ℝ → Prop} {V H y : ℝ}

def Frozen (p : StripChain E a b) (x : E) (U : ℕ → ℝ → Prop)
    (F : ℕ → ℝ × E × E → ℝ) (V : ℝ) : Prop :=
  ∀ i < p.n, ∀ u ∈ p.arc i, U i u →
    NearLip (F i) (p.frame x i u) ∧ LocalRay (F i) (p.frame x i u)
      (direction ((p.field i).joint (p.frame x i u))) V

theorem Frozen.bound (h : p.Frozen x U F V) (hj : j < p.n) (ht : t ∈ p.arc j)
    (hu : p.Until U j t) {i : ℕ} (hi : i ≤ j) :
    |p.seen x F i (p.cut t (i+1)) - p.seen x F i (p.time i)| ≤
      (p.cut t (i+1) - p.time i)*V := by
  have hs : Icc (p.time i) (p.cut t (i+1)) ⊆ p.arc i :=
    Icc_subset_Icc le_rfl (min_le_left _ _)
  have hh (s) (hz : s ∈ Icc (p.time i) (p.cut t (i+1))) :=
    h i (hi.trans_lt hj) s (hs hz) (hu.at_time hi (hs hz) (hz.2.trans (min_le_right _ _)))
  have he := p.transport x hs (fun s hz => (hh s hz).1)
    (fun s hz => (hh s (Ico_subset_Icc_self hz)).2)
  have hc := he.cost (le_min (p.le i) ((p.order hi).trans ht.1))
  rw [Real.dist_eq,mul_comm] at hc
  exact hc

def Resets (p : StripChain E a b) (π : E →L[ℝ] MatrixData) (x : E)
    (U : ℕ → ℝ → Prop) (F : ℕ → ℝ × E × E → ℝ) (V H : ℝ) : Prop :=
  ∀ i, i+1 < p.n → U i (p.time (i+1)) → U (i+1) (p.time (i+1)) →
    ∃ z, |z-p.seen x F i (p.time (i+1))| ≤ V ∧
      |p.seen x F (i+1) (p.time (i+1))-z| ≤ H*‖π (p.node x (i+1))-π (p.node x i)‖

def Refresh (p : StripChain E a b) (π : E →L[ℝ] MatrixData) (x : E)
    (F : ℕ → ℝ × E × E → ℝ) (V H : ℝ) (j : ℕ) (t y : ℝ) : Prop :=
  ∃ z, |z-p.seen x F j t| ≤ V ∧
    |y-z| ≤ H*‖π (p.piece x j t)-π (p.node x j)‖

structure Varying (p : StripChain E a b) (π : E →L[ℝ] MatrixData) (x : E)
    (U : ℕ → ℝ → Prop) (F : ℕ → ℝ × E × E → ℝ) (K N δ c d : ℝ) : Prop where
  fixed : p.Frozen x U F (fieldCost K N c)
  change : p.Resets π x U F (fieldCost K N c) (sensitivity K N δ d)

end StripChain
end Critical.Trajectory
