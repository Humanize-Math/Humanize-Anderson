import PaperAlignment.VaryOriginShift

/-! Identification of the centroid and convergence for the full sequence
by re-centering each subsequence using a single nonzero cluster law. -/
noncomputable section
namespace Critical.VaryEndpoint
open PAM4D FixedMass MeasureTheory Filter Topology Set
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u s t : ℝ} {x : ℕ → Frame} {c d : ℕ → ℝ}

theorem Marks.zero_subseq (h : Marks φ W u) (hi : Shape.Inclusion φ W u)
    (hw : Window atTop u (fun n => (x n).i) (fun n => (x n).G)) :
    ∃ (ρ : ℕ → ℕ) (b : ℕ → ℝ), StrictMono ρ ∧
      Tendsto (fun n => (x (ρ n)).law φ W (b n)) atTop (𝓝 (Shape.laws φ W u 0)) := by
  obtain ⟨ρ,c,s,hρ,hc⟩ := has_seed (x := x) hi hw
  let b := fun n => c n + (x (ρ n)).i.width*(-s)
  have he (n) : (b n-c n) / (x (ρ n)).i.width = -s := by
    unfold b
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (x (ρ n)).i.width_pos.ne']
  have hh := h.from_seed (x := x ∘ ρ) (c := c) (d := b) (t := -s) hi
    (hw.along hρ.tendsto_atTop) hc (tendsto_const_nhds.congr (fun n => (he n).symm))
  rw [add_neg_cancel] at hh
  exact ⟨ρ,b,hρ,hh⟩

theorem Marks.origin (h : Marks φ W u) (hi : Shape.Inclusion φ W u)
    (hw : Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hc : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 (Shape.laws φ W u 0))) :
    Tendsto (fun n => ((x n).referenceMass φ W - c n) / (x n).i.width) atTop (𝓝 0) := by
  let Q := fun n r => score ((x n).law φ W (c n+(x n).i.width*r))
  have hp (n) : Profile (Q n) := ((x n).profile φ W).affine (c n) (x n).i.width_pos
  have he (n) : center (Q n) = ((x n).referenceMass φ W-c n) / (x n).i.width :=
    center_affine ((x n).profile φ W) (c n) (x n).i.width_pos
  have hs (r : ℕ → ℝ) (n) : (c n+(x n).i.width*r n-c n) / (x n).i.width = r n := by
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (x n).i.width_pos.ne']
  have hh := (tendsto_center_moving (P := score ∘ Shape.laws φ W u)
    hp (family_positive (Shape.family φ W u))
    (fun z t hz => by
      have ht := h.from_seed (x := x) (c := c) (d := fun n => c n+(x n).i.width*z n)
        (t := t) hi hw hc (by simp_rw [hs]; exact hz)
      rw [zero_add] at ht
      exact (score_cont.tendsto _).comp ht)
    (fun z hz => h.from_seed_escape (x := x) (c := c)
      (d := fun n => c n+(x n).i.width*z n) hi hw hc (by simp_rw [hs]; exact hz))).2
  simp_rw [he,(family_profile (Shape.family φ W u)).2] at hh
  exact hh

theorem Marks.limit (h : Marks φ W u) (hi : Shape.Inclusion φ W u) :
    Limit φ W u (Shape.laws φ W u) := by
  constructor
  · intro x c m hw hm
    apply tendsto_of_subseq_tendsto
    intro σ hσ
    obtain ⟨ρ,b,hρ,hb⟩ := h.zero_subseq (x := x ∘ σ) hi (hw.along hσ)
    have ht := hσ.comp hρ.tendsto_atTop
    let y := x ∘ σ ∘ ρ
    let d := c ∘ σ ∘ ρ
    have hu := h.origin (x := y) (c := b) hi (hw.along ht) hb
    have hv := (hm.comp ht).add hu
    rw [add_zero] at hv
    have hd : Tendsto (fun n => (d n - b n) / (y n).i.width) atTop (𝓝 m) := by
      apply hv.congr
      intro n
      change (d n-(y n).referenceMass φ W)/(y n).i.width +
        ((y n).referenceMass φ W-b n)/(y n).i.width = _
      rw [← add_div,sub_add_sub_cancel]
    have hf := h.from_seed (x := y) (c := b) (d := d) hi (hw.along ht) hb hd
    rw [zero_add] at hf
    exact ⟨ρ,hf⟩
  intro x c hw hm
  apply tendsto_of_subseq_tendsto
  intro σ hσ
  obtain ⟨ρ,b,hρ,hb⟩ := h.zero_subseq (x := x ∘ σ) hi (hw.along hσ)
  have ht := hσ.comp hρ.tendsto_atTop
  let y := x ∘ σ ∘ ρ
  let d := c ∘ σ ∘ ρ
  have hu := h.origin (x := y) (c := b) hi (hw.along ht) hb
  refine ⟨ρ,h.from_seed_escape (x := y) (c := b) (d := d) hi (hw.along ht) hb ?_⟩
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [(hm.comp ht).eventually (eventually_ge_atTop (A+1)),
    hu.abs.eventually (ge_mem_nhds (by norm_num : |(0:ℝ)| < 1))] with n hn hn'
  change A+1 ≤ |(d n-(y n).referenceMass φ W)/(y n).i.width| at hn
  have he := abs_sub ((d n-b n)/(y n).i.width) (((y n).referenceMass φ W-b n)/(y n).i.width)
  rw [← sub_div,sub_sub_sub_cancel_right] at he
  linarith only [hn,hn',he]

end Critical.VaryEndpoint
