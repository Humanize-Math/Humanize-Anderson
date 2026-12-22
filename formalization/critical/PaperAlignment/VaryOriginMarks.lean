import PaperAlignment.ShapeClusterMatch
import PaperAlignment.VaryEndpointMeterCompact
import PaperAlignment.VaryEndpointScore

/-! The displacement identity needed at two *surviving* masses.
It suffices to prove this on sequences with two nonzero limits.
Continuity will rule out vanishing limits at bounded shifts. -/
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

def Marks (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ) : Prop :=
  ∀ (x : ℕ → Frame) (c d : ℕ → ℝ) (s t : ℝ),
    Window atTop u (fun n => (x n).i) (fun n => (x n).G) →
    Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 (Shape.laws φ W u s)) →
    Tendsto (fun n => (x n).law φ W (d n)) atTop (𝓝 (Shape.laws φ W u t)) →
    Tendsto (fun n => (d n - c n) / (x n).i.width) atTop (𝓝 (t-s))

theorem Window.along (hw : Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    {ρ : ℕ → ℕ} (h : Tendsto ρ atTop atTop) :
    Window atTop u (fun n => (x (ρ n)).i) (fun n => (x (ρ n)).G) :=
  ⟨hw.cutoff.comp h,h.eventually hw.symmetric,
    ⟨_,h.eventually hw.size.choose_spec⟩,hw.reciprocal.comp h⟩

theorem canonical_subsequence (h : Shape.Inclusion φ W u)
    (hw : Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hne : ¬Tendsto (fun n => score ((x n).law φ W (c n))) atTop (𝓝 0)) :
    ∃ (ρ : ℕ → ℕ) (s : ℝ), StrictMono ρ ∧
      Tendsto (fun n => (x (ρ n)).law φ W (c (ρ n))) atTop (𝓝 (Shape.laws φ W u s)) := by
  obtain ⟨ρ,ν,hρ,hν,hng,_⟩ := cluster_of_not_escape (x := x) (c := c) hw hne
  obtain ⟨s,rfl⟩ := h (x ∘ ρ) (c ∘ ρ) ν (hw.along hρ.tendsto_atTop) hν (score_positive ν hng)
  exact ⟨ρ,s,hρ,hν⟩

theorem has_seed (h : Shape.Inclusion φ W u)
    (hw : Window atTop u (fun n => (x n).i) (fun n => (x n).G)) :
    ∃ (ρ : ℕ → ℕ) (c : ℕ → ℝ) (s : ℝ), StrictMono ρ ∧
      Tendsto (fun n => (x (ρ n)).law φ W (c n)) atTop (𝓝 (Shape.laws φ W u s)) := by
  obtain ⟨I,δ,hδ,hI,_,_,hb⟩ := (physical_bands_any_noise φ W (x := x) hw).1
  let c (n : ℕ) := (I n).1
  have hn : ¬Tendsto (fun n => score ((x n).law φ W (c n))) atTop (𝓝 0) := by
    intro ht
    obtain ⟨n,h₀,h₁⟩ := (hb.and (ht.eventually (gt_mem_nhds hδ))).exists
    exact (not_lt.mpr (h₀.2 _ ⟨le_rfl,(hI n).le⟩).2) h₁
  obtain ⟨ρ,s,hρ,hh⟩ := canonical_subsequence (c := c) h hw hn
  exact ⟨ρ,c ∘ ρ,s,hρ,hh⟩

end Critical.VaryEndpoint
