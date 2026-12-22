import Critical.StripRay

/-! A finite sequence of admissible linear motions may be telescoped
at a common base point. No continuity of the choice of motion is used. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ}

variable {X : Type*} [PseudoMetricSpace X] {F : E → X} {v w x : E} {V W : ℝ}

/-- The bound is valid for nearby starting points as well.
The size of the neighborhood may depend on the observable. -/
def LocalRay (F : E → X) (x v : E) (V : ℝ) : Prop :=
  ∀ r > V, ∃ s ∈ 𝓝 x, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z ∈ s,
    dist (F (z+h • v)) (F z) ≤ r*h

namespace LocalRay

theorem ray (h : LocalRay F x v V) : Ray F x v V := by
  intro r hr
  obtain ⟨_,hs,hh⟩ := h r hr
  exact hh.mono fun _ h' => h' x (mem_of_mem_nhds hs)

theorem zero : LocalRay F x 0 0 := by
  intro r hr
  refine ⟨univ,univ_mem,?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh
  intro z _
  rw [smul_zero,add_zero,dist_self]
  exact mul_nonneg hr.le (mem_Ioi.mp hh).le

theorem smul (h : LocalRay F x v V) {c : ℝ} (hc : 0 ≤ c) :
    LocalRay F x (c • v) (c*V) := by
  rcases hc.eq_or_lt with he|hc
  · rw [← he,zero_smul,zero_mul]
    exact zero
  intro r hr
  obtain ⟨s,hs,hh⟩ := h (r/c) ((lt_div_iff₀ hc).mpr (by rwa [mul_comm]))
  have ht : Tendsto (fun u => u*c) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [id_eq,zero_mul] using
        (continuousWithinAt_id (s := Ioi (0:ℝ)) (x := 0)).tendsto.mul_const c
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact mem_Ioi.mpr (mul_pos (mem_Ioi.mp hu) hc)
  refine ⟨s,hs,?_⟩
  filter_upwards [ht.eventually hh] with u hu
  intro z hz
  rw [smul_smul]
  exact (hu z hz).trans_eq (by field_simp; ring)

theorem add (h : LocalRay F x v V) (g : LocalRay F x w W) :
    LocalRay F x (v+w) (V+W) := by
  intro r hr
  let ε := (r-(V+W))/2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨s,hs,hh⟩ := h (V+ε) (by linarith)
  obtain ⟨t,ht,hu⟩ := g (W+ε) (by linarith)
  have hc : ContinuousAt (fun z : E × ℝ => z.1 + z.2 • v) (x,0) := by fun_prop
  have hp : ∀ᶠ z : E × ℝ in 𝓝 (x,0), z.1 + z.2 • v ∈ t :=
    hc.eventually (by simpa only [zero_smul,add_zero] using ht)
  rw [nhds_prod_eq] at hp
  obtain ⟨s₁,hs₁,t₁,ht₁,hst⟩ := Filter.mem_prod_iff.mp hp
  refine ⟨s ∩ s₁,inter_mem hs hs₁,?_⟩
  filter_upwards [hh,hu,mem_nhdsWithin_of_mem_nhds ht₁] with u h₁ h₂ h₃
  intro z hz
  have h₄ : z+u • v ∈ t := hst (show (z,u) ∈ s₁ ×ˢ t₁ from ⟨hz.2,h₃⟩)
  rw [smul_add,← add_assoc]
  refine (dist_triangle _ (F (z+u • v)) _).trans
    ((add_le_add (h₂ _ h₄) (h₁ z hz.1)).trans_eq ?_)
  unfold ε
  ring

theorem sum {ι : Type*} (I : Finset ι) (d : ι → E) (v : ι → ℝ)
    (h : ∀ i ∈ I, LocalRay F x (d i) (v i)) :
    LocalRay F x (∑ i ∈ I, d i) (∑ i ∈ I, v i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (F := F) (x := x))
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end LocalRay
end Critical.Trajectory
