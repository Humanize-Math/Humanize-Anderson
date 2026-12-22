import Critical.StripSteady

/-! A single local error estimate pays for crossing an integer
and for resetting the reference kinetic matrix. -/
noncomputable section
namespace Critical.Trajectory.StripChain
open Filter Set Chart Topology Body
set_option maxHeartbeats 320000

variable {a b t K N δ c d V H y₀ y₁ : ℝ} {p : StripChain Body a b}
  {F : ℕ → ℝ × Body × Body → ℝ} {U : ℕ → ℝ → Prop} {x : Body} {j : ℕ}

def Transitions (p : StripChain Body a b) (x : Body) (U : ℕ → ℝ → Prop)
    (F : ℕ → ℝ × Body × Body → ℝ) (V H : ℝ) : Prop :=
  ∀ i, i+1 < p.n → U i (p.time (i+1)) → U (i+1) (p.time (i+1)) →
    |p.seen x F (i+1) (p.time (i+1)) - p.seen x F i (p.time (i+1))| ≤
      V+H*‖kinetic (p.node x (i+1))-kinetic (p.node x i)‖

theorem Steady.sampled (h : p.Steady x U F (fieldCost K N c))
    (hV : 0 ≤ fieldCost K N c) (hH : 0 ≤ sensitivity K N δ d)
    (hc : p.Transitions x U F (fieldCost K N c) (sensitivity K N δ d))
    (ht : t ∈ p.arc j)
    (ha : |y₀-p.seen x F 0 (p.time 0)| ≤ fieldCost K N c/2)
    (hb : |y₁-p.seen x F j t| ≤ fieldCost K N c/2+
      sensitivity K N δ d * ‖kinetic (p.piece x j t)-kinetic (p.node x j)‖) :
    p.Sampled x U K N δ c d j t y₀ y₁ := by
  let z := y₀-p.seen x F 0 (p.time 0)
  obtain ⟨G,hG,he⟩ := (h.translate z).extend hV
  have eq (i : ℕ) (u : ℝ) (hu : u ∈ p.arc i) :
      p.seen x G i u = p.seen x F i u+z := he i u hu
  refine ⟨G,⟨hG,?_⟩,?_,?_⟩
  · intro i hi hu hv
    apply split_distance hV (mul_nonneg hH (norm_nonneg _))
    rw [eq _ _ (left_mem_Icc.mpr (p.le (i+1))),eq _ _ (right_mem_Icc.mpr (p.le i)),
      add_sub_add_right_eq_sub]
    exact hc i hi hu hv
  · rw [eq _ _ (left_mem_Icc.mpr (p.le 0))]
    unfold z
    ring
  apply split_distance hV (mul_nonneg hH (norm_nonneg _))
  rw [eq _ _ ht,abs_le]
  unfold z
  constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb]

end Critical.Trajectory.StripChain
