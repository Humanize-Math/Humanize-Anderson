import PaperAlignment.RulesVariation

/-! Any fixed finite list of additional readings can be selected jointly
with the original sensors. The local choices agree on a neighborhood after
an arbitrary strict increase of the extra variation budget. -/
noncomputable section
namespace Critical.Trajectory.Rules
open Filter Set Topology Lifts Chart
open scoped ENNReal ContDiff
set_option maxHeartbeats 630000

variable {ι : Type} [Finite ι] {r : Rules} {N η V U : ℝ} {n : ℕ}
    {F : ι → StripPoint → ℝ}

theorem readings_near {x : StripPoint} {d : Body} (hu : V < U)
    (hf : ∀ i, LocalRay (F i) x (direction d) V) :
    ∀ᶠ u in 𝓝 x, ∀ i, LocalRay (F i) u (direction d) U := by
  refine eventually_all.mpr fun i => ?_
  obtain ⟨s,hs,hh⟩ := hf i U hu
  filter_upwards [eventually_eventually_nhds.mpr hs] with u hu
  intro b hb
  refine ⟨s,hu,?_⟩
  filter_upwards [hh,self_mem_nhdsWithin] with h hh' hp
  exact fun z hz => (hh' z hz).trans (mul_le_mul_of_nonneg_right hb.le (mem_Ioi.mp hp).le)

def additional (s : Sensors Body) (F : ι → StripPoint → ℝ) (U : ℝ) : Sensors Body where
  ι := ι
  X := fun _ => ℝ
  metric := fun _ => inferInstance
  read := F
  use := fun _ => univ
  rate := fun _ => U
  allowed := s.good
  convex := s.convex_good

theorem paper_with_readings (hD : IsCompact (r.domain N n))
    (hn : 0 < N) (he : 0 < η) (hv : 0 ≤ V) (hu : V < U)
    (h : ∀ x ∈ r.domain N n, ∃ d ∈ velocities Body.kinetic (moveCost r.K N r.δ),
      (∀ᶠ u in 𝓝[r.domain N n] x, d ∈ (r.tests N n).good u) ∧
        ∀ i, NearLip (F i) x ∧ LocalRay (F i) x (direction d) V) :
    ∃ v : PaperField r N n η,
      ∀ i, v.Controls (PaperField.Region r N n η) (F i) U := by
  let D := r.domain N n ∩ {p : StripPoint | η ≤ p.2.1.2.1}
  have hd : IsCompact D := hD.inter_right (isClosed_le continuous_const (by fun_prop))
  let s := additional (r.tests N n) F U
  have hl : s.LocalChoice D (velocities Body.kinetic (moveCost r.K N r.δ)) := by
    intro x hx
    obtain ⟨d,hv,hg,hf⟩ := h x hx.1
    refine ⟨d,hv,?_⟩
    filter_upwards [hg.filter_mono (nhdsWithin_mono _ inter_subset_left),
      (readings_near (F:=F) hu (fun i => (hf i).2)).filter_mono nhdsWithin_le_nhds]
      with u hm hr
    exact ⟨hm,fun i _ => hr i⟩
  have hk : 0 < r.K := lt_of_lt_of_le (by norm_num) r.size
  have hm : 0 ≤ moveCost r.K N r.δ := by
    unfold moveCost; positivity
  obtain ⟨w,hw,hw',hdw,hs,hm,hp,ht⟩ := s.field hd (fun _ hx => he.trans_le hx.2) hm hl
  let v : PaperField r N n η :=
    ⟨w,hw,hw',hdw,hs,fun p h₀ h₁ => by
      obtain ⟨d,h₁,h₂⟩ := hm p ⟨h₀,h₁⟩
      exact ⟨d,h₁.1,h₂⟩⟩
  refine ⟨v,fun i => ?_⟩
  have hf (p) (hh : PaperField.Region r N n η p) : NearLip (F i) (fromPaper p) := by
    obtain ⟨_,_,_,hf⟩ := h _ hh.1
    exact (hf i).1
  constructor
  · intro p hh
    exact hp i p ⟨fromPaper p,⟨hh.1,hh.2.1⟩,toPaper_fromPaper hh.2.2⟩
      (mem_univ _) (hf p hh)
  intro a b γ hγ h'
  apply ht i (hv.trans hu.le) γ h' (fun t hz => hf _ (hγ t hz))
  intro t hz
  obtain ⟨h₁,h₂,h₃⟩ := hγ t hz
  exact ⟨_,⟨⟨h₁,h₂⟩,mem_univ _⟩,toPaper_fromPaper h₃⟩

end Critical.Trajectory.Rules
