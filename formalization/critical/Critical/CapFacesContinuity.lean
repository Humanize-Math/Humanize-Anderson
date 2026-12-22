import Critical.CapFaces

/-! Continuity on the disjoint union follows from joint continuity
on each closed piece. No regularity of the stopping time is needed. -/
noncomputable section
namespace Critical.Cap.Faces
open Set Filter Topology
set_option maxHeartbeats 260000

variable (p : Faces) {X : Type*} [TopologicalSpace X] {D : Set X}
  {F : X → ℕ → ℝ → ℝ}

def read (F : X → ℕ → ℝ → ℝ) (z : X × ℝ) := F z.1 (p.index z.2) (p.time z.2)

theorem read_cont (hc : ∀ i ≤ p.k, ContinuousOn (fun z : X × ℝ => F z.1 i z.2)
    (D ×ˢ p.arc i)) : ContinuousOn (p.read F) (D ×ˢ p.all) := by
  rintro ⟨x,t⟩ ⟨hx,ht⟩
  let i := p.index t
  let f (z : X × ℝ) := (z.1,z.2 - (i:ℝ))
  have hf : Continuous f := continuous_fst.prodMk (continuous_snd.sub continuous_const)
  have he : ∀ᶠ z in 𝓝[D ×ˢ p.all] (x,t), p.index z.2 = i := by
    have hh : ContinuousWithinAt Prod.snd (D ×ˢ p.all) (x,t) := continuous_snd.continuousWithinAt
    exact (hh.tendsto_nhdsWithin (fun _ hz => hz.2)).eventually (p.nearby ht)
  have hs : ∀ᶠ z in 𝓝[D ×ˢ p.all] (x,t), f z ∈ D ×ˢ p.arc i := by
    filter_upwards [self_mem_nhdsWithin,he] with z hz hi
    have h := (p.at_index hz.2).2
    rw [hi] at h
    exact ⟨hz.1,h⟩
  have hh : Tendsto f (𝓝[D ×ˢ p.all] (x,t)) (𝓝[D ×ˢ p.arc i] (f (x,t))) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf.continuousWithinAt,hs⟩
  have ha := p.at_index ht
  have hu := hc i ha.1 (f (x,t)) ⟨hx,ha.2⟩
  refine (hu.tendsto.comp hh).congr' ?_
  filter_upwards [he] with z hz
  simp only [Function.comp_apply,read,time,hz,f]

omit [TopologicalSpace X] in
theorem read_eq (x : X) (F : X → ℕ → ℝ → ℝ)
    {i : ℕ} (hi : i ≤ p.k) {u : ℝ} (hu : u ∈ p.arc i) :
    p.read F (x,u+i) = F x i u := by
  simp only [read,p.index_eq hi hu,p.time_eq hi hu]

theorem first : IsLeast p.all (p.r 0) := by
  constructor
  · refine ⟨0,Nat.zero_le _,?_⟩
    rw [Nat.cast_zero,sub_zero]
    exact left_mem_Icc.mpr (p.ordered (Nat.zero_le _))
  rintro t ⟨i,_,ht⟩
  exact ((p.ordered (Nat.zero_le i)).trans ht.1).trans (sub_le_self t (Nat.cast_nonneg i))

theorem time_last : p.time p.last = p.r p.k :=
  p.time_eq le_rfl (left_mem_Icc.mpr (p.ordered (Nat.le_succ _)))

theorem time_first : p.time (p.r 0) = p.r 0 := by
  simpa only [Nat.cast_zero,add_zero] using p.time_eq (Nat.zero_le p.k)
    (left_mem_Icc.mpr (p.ordered (Nat.zero_le _)))

end Critical.Cap.Faces
