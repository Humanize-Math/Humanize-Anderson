import Critical.StripStability

/-! Composition with a reset at every prescribed time. The incoming
point is also the new anchor, including when a piece has zero length. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ}

structure StripChain (E : Type*) [NormedAddCommGroup E] (a b : ℝ) where
  n : ℕ
  time : ℕ → ℝ
  start : time 0 = a
  stop : time n = b
  order : Monotone time
  field : ℕ → StripField E

namespace StripChain
variable [CompleteSpace E] (p : StripChain E a b) {j : ℕ}

def arc (j : ℕ) := Icc (p.time j) (p.time (j+1))

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem le (j : ℕ) : p.time j ≤ p.time (j+1) := p.order (Nat.le_succ j)

def node (x : E) : ℕ → E
  | 0 => x
  | j+1 => (p.field j).advance (p.le j) (node x j) (p.time (j+1))

def piece (x : E) (j : ℕ) := (p.field j).advance (p.le j) (p.node x j)

theorem initial (x : E) : p.node x 0 = x := rfl
theorem left (x : E) (j : ℕ) : p.piece x j (p.time j) = p.node x j :=
  (p.field j).start (p.le j) _
theorem right (x : E) (j : ℕ) : p.piece x j (p.time (j+1)) = p.node x (j+1) := rfl

theorem node_cont (j : ℕ) : Continuous (fun x => p.node x j) := by
  induction j with
  | zero => exact continuous_id
  | succ j ih => exact ((p.field j).end_cont (p.le j)).comp ih

theorem continuous_data (ht : t ∈ p.arc j) : Continuous (fun x => p.piece x j t) :=
  ((p.field j).advance_cont (p.le j) ht).comp (p.node_cont j)

theorem solves (x : E) (ht : t ∈ p.arc j) :
    HasDerivAt (p.piece x j) ((p.field j).v t (p.piece x j t,p.node x j)) t :=
  (p.field j).advance_deriv _ _ ht

theorem continuous_time (x : E) (j : ℕ) : ContinuousOn (p.piece x j) (p.arc j) :=
  fun _ ht => (p.solves x ht).continuousAt.continuousWithinAt

theorem full_cont {X : Type*} [TopologicalSpace X] {D : Set X} {f : X → E}
    (h : ContinuousOn f D) : ContinuousOn (fun z => p.node (f z) p.n) D :=
  (p.node_cont p.n).comp_continuousOn h

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem covers {t : ℝ} (ht : t ∈ Icc a b) (hn : 0 < p.n) : ∃ j < p.n, t ∈ p.arc j := by
  classical
  have he : ∃ j, j < p.n ∧ t ≤ p.time (j+1) := by
    refine ⟨p.n-1,by omega,?_⟩
    rw [Nat.sub_add_cancel hn,p.stop]
    exact ht.2
  obtain ⟨hj,hle⟩ := Nat.find_spec he
  refine ⟨_,hj,?_,hle⟩
  generalize h : Nat.find he = k at hj ⊢
  cases k with
  | zero => rw [p.start]; exact ht.1
  | succ k =>
    have hh := Nat.find_min he (show k < Nat.find he by omega)
    exact le_of_not_ge (fun hh' => hh ⟨by omega,hh'⟩)

end StripChain
end Critical.Trajectory
