import PaperAlignment.TraceLayer

/-! Resolve the masked comparison without a common bound for p_w.
The estimate is for the original coupling at all prefixes simultaneously. -/
noncomputable section
namespace Critical.Modes.Insertions
open PAM4D FixedMass Readout MeasureTheory Filter Seed
open scoped ENNReal FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : Ω → Hamiltonian} {N C β : ℝ} (p : Insertions μ A N C β)

structure LocalCosts (F : ℝ) where
  run : ∀ ω, ∃ d : Run p.layer ω p.k p.D p.δ p.B, p.B / d.τ ≤ Real.exp (6*N)
  large : ∀ i < p.k, Real.exp (-6*N) ≤ (p.layer i).t
  b : ∀ i, CellsData Ω (p.cells i)
  keys : ∀ i < p.k, (p.layer i).K = (b i).K
  e : ∀ i, Regions (p.cells i) (p.layer i).t
  A₀ : ℕ → ℝ
  err : ℕ → ℝ
  positive : 0 ≤ F
  signs : ∀ i < p.k, 0 ≤ A₀ i ∧ 0 ≤ err i
  price : ∀ i < p.k, (e i).price p.δ (A₀ i) ≤ F * (p.layer i).t⁻¹
  local_cost : ∀ i < p.k, Local μ (p.layer i) (b i) (e i).E (A₀ i) p.δ (err i)

namespace LocalCosts
variable {p} {F σ : ℝ} (d : p.LocalCosts F)

def weight (i : ℕ) := (p.layer i).t⁻¹ * peak μ (d.b i)

def fee (i : ℕ) := (p.cells i : ℝ) * d.err i

include d in
theorem join (i : ℕ) (hi : i < p.k) (hσ : 0 < σ) :
    p.inverse σ i (fun _ => true) = p.inverse σ (i+1) (fun _ => false) := by
  rw [p.inverse_empty]
  funext ω
  have hu := ((p.layer i).sample (fun _ => true)).atDamping_spec σ hσ ω
  rw [(d.run ω).choose.join i hi] at hu
  exact hu.unique ((p.layer (i+1)).start.atDamping_spec σ hσ ω)

theorem sites (hσ : 0 < σ) (hu : σ ≤ 1) (i : ℕ) (hi : i < p.k)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Nonempty (SiteEstimate (traceMean μ (((p.layer i).layer μ).level.Y N))
      (siteMean μ (p.inverse σ i)) t (σ⁻¹^2 * F * d.weight i) (σ⁻¹^2 * d.fee i)) := by
  refine layer_sites μ _ _ _ _ hσ (p.scalarCost i hσ hu) ht (d.keys i hi)
    (d.e i) (d.price i hi) (d.signs i hi).1 (d.signs i hi).2 (d.local_cost i hi) ?_
  intro x ω
  exact overlap (d.run ω).choose i hi x (by linarith only [p.ready.2.1]) (d.large i hi)
    (d.run ω).choose_spec (d.e i) (d.signs i hi).1

end LocalCosts
end Critical.Modes.Insertions
