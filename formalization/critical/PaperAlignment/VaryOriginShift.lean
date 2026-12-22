import PaperAlignment.VaryOriginAlive

/-! Moving limits and escape based at any sequence realizing a
nonzero limiting kernel. No convergence of the centroids is assumed. -/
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

theorem Marks.from_seed (h : Marks φ W u) (hi : Shape.Inclusion φ W u)
    (hw : Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hc : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 (Shape.laws φ W u s)))
    (hd : Tendsto (fun n => (d n-c n) / (x n).i.width) atTop (𝓝 t)) :
    Tendsto (fun n => (x n).law φ W (d n)) atTop (𝓝 (Shape.laws φ W u (s+t))) := by
  apply tendsto_of_subseq_tendsto
  intro σ hσ
  have hh : ∀ᶠ n in atTop, |(d n-c n)/(x n).i.width| ≤ |t|+1 :=
    hd.abs.eventually (ge_mem_nhds (by linarith only : |t| < |t|+1))
  have hz := h.alive (x := x ∘ σ) (c := c ∘ σ) (d := d ∘ σ) hi (hw.along hσ)
    (hc.comp hσ) (by positivity : 0 < |t|+1) (hσ.eventually hh)
  obtain ⟨ρ,y,hρ,hy⟩ := canonical_subsequence (x := x ∘ σ) (c := d ∘ σ) hi (hw.along hσ) hz
  have ht := hσ.comp hρ.tendsto_atTop
  have he := tendsto_nhds_unique (hd.comp ht)
    (h (x ∘ σ ∘ ρ) (c ∘ σ ∘ ρ) (d ∘ σ ∘ ρ) s y (hw.along ht) (hc.comp ht) hy)
  rw [show s + t = y by linarith only [he]]
  exact ⟨ρ,hy⟩

theorem Marks.from_seed_escape (h : Marks φ W u) (hi : Shape.Inclusion φ W u)
    (hw : Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hc : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 (Shape.laws φ W u s)))
    (hd : Tendsto (fun n => |(d n-c n) / (x n).i.width|) atTop atTop) :
    Tendsto (fun n => score ((x n).law φ W (d n))) atTop (𝓝 0) := by
  by_contra hn
  obtain ⟨σ,y,hσ,hy⟩ := canonical_subsequence (x := x) (c := d) hi hw hn
  have ht := hσ.tendsto_atTop
  have he := h (x ∘ σ) (c ∘ σ) (d ∘ σ) s y (hw.along ht) (hc.comp ht) hy
  obtain ⟨n,h₀,h₁⟩ := ((hd.comp ht).eventually (eventually_ge_atTop (|y-s|+1)) |>.and
    (he.abs.eventually (gt_mem_nhds (by linarith only : |y-s| < |y-s|+1)))).exists
  exact not_lt.mpr h₀ h₁

end Critical.VaryEndpoint
