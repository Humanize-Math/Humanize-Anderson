import Critical.TransitArcBackTrace

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Shield.Alarm.Mass (radiusTime radius_deriv pos)
open Set Filter Topology
set_option maxHeartbeats 270000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tick : ℕ → ℝ} {Y F : ℕ → ℝ → E} {i j l : ℕ} {r t y K A : ℝ}

theorem peak (hi : r ∈ Icc (tick i) (tick (i+1))) (hij : i ≤ j) (hr : r ≤ y)
    (hd : Each tick i j r y (fun n u => HasDerivAt (Y n) (F n u) u)) :
    ∃ (l : ℕ) (t : ℝ), l ∈ Icc i j ∧ t ∈ Icc (tick l) (tick (l+1)) ∧ t ∈ Icc r y ∧
      Each tick i j r y (fun n u => radiusTime u * ‖Y n u‖ ≤ radiusTime t * ‖Y l t‖) := by
  let V (n : ℕ) (u : ℝ) := radiusTime u * ‖Y n u‖
  let D (n : ℕ) := Icc (tick n) (tick (n+1)) ∩ Icc r y
  let S := ⋃ n ∈ Icc i j, V n '' D n
  have hc : IsCompact S := by
    refine (Set.finite_Icc i j).isCompact_biUnion fun n hn =>
      (isCompact_Icc.inter_right isClosed_Icc).image_of_continuousOn ?_
    intro u hu
    exact ((radius_deriv u).continuousAt.mul (hd n hn u hu.1 hu.2).continuousAt.norm).continuousWithinAt
  have hs : S.Nonempty :=
    ⟨V i r,Set.mem_iUnion₂.mpr ⟨i,⟨le_rfl,hij⟩,r,⟨hi,left_mem_Icc.mpr hr⟩,rfl⟩⟩
  obtain ⟨x,hx,hb⟩ := hc.exists_isMaxOn hs (continuousOn_id : ContinuousOn id S)
  obtain ⟨l,hl,t,ht,rfl⟩ := Set.mem_iUnion₂.mp hx
  refine ⟨l,t,hl,ht.1,ht.2,?_⟩
  intro n hn u hu h
  exact hb (show V n u ∈ S from Set.mem_iUnion₂.mpr ⟨n,hn,u,⟨hu,h⟩,rfl⟩)

theorem backwards (hm : Monotone tick)
    (hi : r ∈ Icc (tick i) (tick (i+1))) (hj : y ∈ Icc (tick j) (tick (j+1)))
    (hij : i ≤ j) (hr : r ≤ y) (ha : 0 ≤ A)
    (hd : Each tick i j r y (fun n u => HasDerivAt (Y n) (F n u) u))
    (hf : Each tick i j r y (fun n u => radiusTime u*‖F n u‖ ≤
      A/2 + radiusTime u*‖Y n u‖/2))
    (ht : radiusTime y*‖Y j y‖ ≤ A/4) (hs : fees tick Y i j ≤ A/4) :
    Each tick i j r y (fun n u => radiusTime u*‖Y n u‖ ≤ A) := by
  obtain ⟨l,t,hl,ht',hy,hp⟩ := peak hi hij hr hd
  let K := A/2 + radiusTime t*‖Y l t‖/2
  have hk : 0 ≤ K := by have := pos t; unfold K; positivity
  have he : Each tick i j r y (fun n u => ‖F n u‖ ≤ K/radiusTime u) := by
    intro n hn u hu hv
    rw [le_div_iff₀ (pos u),mul_comm]
    exact (hf n hn u hu hv).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right (hp n hn u hu hv) zero_le_two))
  have hh := reverse_estimate hm hj hk hd he l hl t ht' hy
  intro n hn u hu hv
  refine (hp n hn u hu hv).trans ?_
  unfold K at hh
  linarith only [hh,ht,hs]

end Critical.Tangent.Cubic.Feed
