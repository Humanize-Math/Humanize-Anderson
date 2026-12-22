import Critical.StripFollowing

/-! No direction is needed on a singleton interval. Use a constant
extension there, leaving every reading and every jump unchanged. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ}

namespace StripChain
variable [CompleteSpace E] {p : StripChain E a b} {x : E} {j : ℕ} {V J y : ℝ}
    {F : ℕ → ℝ × E × E → ℝ} {U : ℕ → ℝ → Prop}

theorem extend_singletons (hV : 0 ≤ V)
    (hl : ∀ i < p.n, p.time i < p.time (i+1) → ∀ u ∈ p.arc i, U i u →
      NearLip (F i) (p.frame x i u) ∧ LocalRay (F i) (p.frame x i u)
        (direction ((p.field i).joint (p.frame x i u))) V)
    (hj : ∀ i, i+1 < p.n → U i (p.time (i+1)) → U (i+1) (p.time (i+1)) →
      |p.seen x F (i+1) (p.time (i+1))-p.seen x F i (p.time (i+1))| ≤ J) :
    ∃ G, p.Along x U G V J ∧ ∀ j, ∀ t ∈ p.arc j, p.seen x G j t = p.seen x F j t := by
  let G (i : ℕ) := if p.time i < p.time (i+1) then F i
    else fun _ => p.seen x F i (p.time i)
  have he (j) (t) (ht : t ∈ p.arc j) : p.seen x G j t = p.seen x F j t := by
    unfold seen G
    split
    · rfl
    next h =>
      have hh := le_antisymm ht.1 (ht.2.trans (le_of_not_gt h))
      simp only [hh,seen]
  refine ⟨G,⟨?_,?_⟩,he⟩
  · intro j hj t ht hu
    unfold G
    split_ifs with hh
    · exact hl _ hj hh _ ht hu
    constructor
    · refine ⟨1,zero_lt_one,univ,univ_mem,fun z _ w _ => ?_⟩
      rw [dist_self,one_mul]
      exact dist_nonneg
    intro r hr
    refine ⟨univ,univ_mem,?_⟩
    filter_upwards [self_mem_nhdsWithin] with h hh
    intro z _
    rw [dist_self]
    exact mul_nonneg (hV.trans hr.le) (mem_Ioi.mp hh).le
  intro i hi hu hv
  rw [he _ _ (left_mem_Icc.mpr (p.le (i+1))),he _ _ (right_mem_Icc.mpr (p.le i))]
  exact hj i hi hu hv

end StripChain
end Critical.Trajectory
