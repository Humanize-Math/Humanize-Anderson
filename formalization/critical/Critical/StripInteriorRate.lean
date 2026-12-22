import Critical.StripMovingPrefix

/-! Continuity suffices at both ends of a piece. The right
directional estimate is used only on the open interval. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Chart Topology Body
open Chart.Partition
set_option maxHeartbeats 260000
variable {a b t K N δ c d V H y₀ y₁ : ℝ} {p : StripChain Body a b}
  {F : ℕ → ℝ × Body × Body → ℝ} {U : ℕ → ℝ → Prop} {x : Body} {j : ℕ}

theorem right_cost {f : ℝ → ℝ} (hab : a ≤ b)
    (hc : ∀ t ∈ Icc a b, ContinuousAt f t)
    (hr : ∀ t ∈ Ioo a b, ∀ r > V, ∀ᶠ u in 𝓝[>] t, dist (f u) (f t) ≤ r*(u-t)) :
    |f b - f a| ≤ (b-a)*V := by
  rcases hab.eq_or_lt with h|h
  · rw [h,sub_self,abs_zero,sub_self,zero_mul]
  have h₀ : Tendsto f (𝓝[>] a) (𝓝 (f a)) :=
    (hc a (left_mem_Icc.mpr h.le)).tendsto.mono_left nhdsWithin_le_nhds
  have h₁ : Tendsto (fun u => (b-u)*V) (𝓝[>] a) (𝓝 ((b-a)*V)) :=
    (show ContinuousAt (fun u => (b-u)*V) a by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto (h₀.const_sub (f b)).abs h₁ ?_
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds h).filter_mono
    (nhdsWithin_le_nhds (s:=Ioi a))] with u hu hu'
  have ha := mem_Ioi.mp hu
  have hg : Slow f u b V := by
    refine ⟨fun z hz => (hc z ⟨ha.le.trans hz.1,hz.2⟩).continuousWithinAt,?_⟩
    exact fun z hz => hr z ⟨ha.trans_le hz.1,hz.2⟩
  rw [← Real.dist_eq,mul_comm]
  exact hg.cost hu'.le

namespace StripChain

def InteriorRate (p : StripChain Body a b) (x : Body) (U : ℕ → ℝ → Prop)
    (F : ℕ → ℝ × Body × Body → ℝ) (V : ℝ) : Prop :=
  ∀ i < p.n, p.time i < p.time (i+1) → ∀ u ∈ p.arc i, U i u →
    ContinuousAt (F i) (p.frame x i u) ∧
    (u ∈ Ioo (p.time i) (p.time (i+1)) →
      NearLip (F i) (p.frame x i u) ∧
      Ray (F i) (p.frame x i u) (direction ((p.field i).joint (p.frame x i u))) V)

theorem InteriorRate.bound (h : p.InteriorRate x U F V)
    (hi : j < p.n) (ht : t ∈ p.arc j) (hu : ∀ u ∈ Icc (p.time j) t, U j u) :
    |p.seen x F j t-p.seen x F j (p.time j)| ≤ (t-p.time j)*V := by
  rcases ht.1.eq_or_lt with he|hl
  · rw [he,sub_self,abs_zero,sub_self,zero_mul]
  have hs : Icc (p.time j) t ⊆ p.arc j := Icc_subset_Icc le_rfl ht.2
  have hg (u) (ha : u ∈ Icc (p.time j) t) :=
    h j hi (hl.trans_le ht.2) u (hs ha) (hu u ha)
  apply right_cost ht.1
  · exact fun u ha => (hg u ha).1.comp (p.frame_deriv x (hs ha)).continuousAt
  intro u ha r hr
  have ha' := Ioo_subset_Icc_self ha
  obtain ⟨hh,h'⟩ := (hg u ha').2 ⟨ha.1,ha.2.trans_le ht.2⟩
  exact h'.follow hh (p.frame_deriv x (hs ha')) hr

end StripChain
end Critical.Trajectory
