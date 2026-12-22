import Critical.MaskedStages
import Critical.NodeData
import Critical.NodeActivation

/-!
# Scalar readout along the physical sequence of insertions

All masks are applied to the same realization. The identity of successive
Hamiltonians, known almost everywhere from the insertion run, suffices to
concatenate the mask integrals. The number of layers in the suffix can
be zero, including when the observation is made at the terminal layer.
-/
noncomputable section
namespace Critical.Readout
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {c : ℝ} {s : Schedule c} {r : Rates s.budget} {b : Activation r}
    {Ω : Type*} [MeasurableSpace Ω] {μ : ProbabilityMeasure Ω}
    {A : Ω → Hamiltonian} {N C β : ℝ} {p : Insertions (μ : Measure Ω) A N C β}
    {m i j k : ℕ}

/-- Mean entry at a deterministic mask of the actual layer. -/
def maskedMean (s : Schedule c) (i : ℕ) (μ : ProbabilityMeasure Ω)
    (p : Insertions (μ : Measure Ω) A N C β) (l j k : ℕ)
    (v : Cells.Mask (p.cells l)) : ℝ :=
  ∫ ω, observation s i ((p.layer l).sample v).A j k ω ∂(μ : Measure Ω)

theorem maskedMean_empty (s : Schedule c) (i : ℕ) (μ : ProbabilityMeasure Ω)
    (p : Insertions (μ : Measure Ω) A N C β) (l j k : ℕ) :
    maskedMean s i μ p l j k (fun _ => false) =
      ∫ ω, observation s i (p.layer l).start.A j k ω ∂(μ : Measure Ω) := by
  rw [maskedMean,CutLayer.sample_empty]

theorem maskedMean_join (s : Schedule c) (i : ℕ) (μ : ProbabilityMeasure Ω)
    (p : Insertions (μ : Measure Ω) A N C β) (l j k : ℕ) (hl : l < p.k) :
    maskedMean s i μ p l j k (fun _ => true) =
      maskedMean s i μ p (l+1) j k (fun _ => false) := by
  rw [maskedMean_empty,maskedMean]
  apply integral_congr_ae
  filter_upwards [p.finish] with ω hω
  simp only [observation,nodes,hω.some.join l hl]

/-- The remaining data for one pair of readout nodes are local to
individual layers of the suffix starting at m. -/
structure MaskedLift (b : Activation r) (i : ℕ) (μ : ProbabilityMeasure Ω)
    (p : Insertions (μ : Measure Ω) A N C β) (m j k : ℕ) where
  d : ℕ → ℝ
  level : ∀ l < p.k-m, ∀ t ∈ Set.Icc (0:ℝ) 1,
    Nonempty (ExtraLift.Level (maskedMean s i μ p (m+l) j k) t (d l))
  count : ((p.k-m : ℕ) : ℝ) ≤ b.C * scale i
  single : ∀ l < p.k-m, ∃ a : ActiveRadius s.β (scale i),
    d l ≤ b.coefficient i * (a.w^2)⁻¹ * a.p + Real.exp (-b.K*scale i)

namespace MaskedLift

def active (h : MaskedLift b i μ p m j k) (hm : m ≤ p.k) :
    ActiveLift b i μ μ (observation s i (p.layer m).start.A j k)
      (observation s i (p.layer p.k).start.A j k) where
  k := p.k-m
  cells l := p.cells (m+l)
  B l := maskedMean s i μ p (m+l) j k
  d := h.d
  first := maskedMean_empty s i μ p m j k
  last := by
    rw [maskedMean_empty,Nat.add_sub_of_le hm]
  join l hl := maskedMean_join s i μ p (m+l) j k (by omega)
  level := h.level
  count := h.count
  single := h.single

/-- It suffices to estimate each actual layer directly at its raw
one-ball cost. The interpolation parameter may enter all local data
of the level, but does not change this radius or its budget. -/
theorem of_radius (hc : p.loss.K * N ≤ b.C * scale i)
    (h : ∀ l, m ≤ l → l < p.k → ∃ a : ActiveRadius s.β (scale i),
      ∀ t ∈ Set.Icc (0:ℝ) 1, Nonempty (ExtraLift.Level (maskedMean s i μ p l j k) t
        (b.coefficient i * (a.w^2)⁻¹ * a.p + Real.exp (-b.K*scale i)))) :
    Nonempty (MaskedLift b i μ p m j k) := by
  classical
  have hh (l : ℕ) (hl : l < p.k-m) := h (m+l) (by omega) (by omega)
  let d (l : ℕ) := if hl : l < p.k-m then
      b.coefficient i * ((hh l hl).choose.w^2)⁻¹ * (hh l hl).choose.p +
        Real.exp (-b.K*scale i)
    else 0
  refine ⟨⟨d,?_,?_,?_⟩⟩
  · intro l hl t ht
    dsimp only [d]
    rw [dif_pos hl]
    exact (hh l hl).choose_spec t ht
  · exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (p.count.trans hc)
  · intro l hl
    refine ⟨(hh l hl).choose,?_⟩
    dsimp only [d]
    rw [dif_pos hl]

end MaskedLift
end Critical.Readout
