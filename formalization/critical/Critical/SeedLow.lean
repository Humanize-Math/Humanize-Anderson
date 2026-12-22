import Critical.LayerRun

/-!
# Low modes of a realized layer

Use the energy ordering of the compact shifted resolvent. For positive
time the sublevel set is finite for every realization, including when
some of the lowest energies are negative.
-/
noncomputable section
namespace Critical.Seed
open Filter

variable {Z : Type} [MeasurableSpace Z] (d : Modes.Sample Z)

theorem finite_low (ω : Z) (δ : ℝ) {t : ℝ} (ht : 0 < t) :
    Set.Finite {j : ℕ | d.energy ω j * t ≤ 5*δ} := by
  have hd : Tendsto (d.energy ω) atTop atTop := d.resolver.diverges ω
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hd.eventually (eventually_gt_atTop (5*δ/t)))
  refine (Set.finite_Iio k).subset ?_
  intro j hj
  exact lt_of_not_ge (fun h => not_lt_of_ge hj ((div_lt_iff₀ ht).mp (hk j h)))

def low (ω : Z) (δ t : ℝ) : Finset ℕ :=
  if ht : 0 < t then (finite_low d ω δ ht).toFinset else ∅

theorem mem_low (ω : Z) (δ : ℝ) {t : ℝ} (ht : 0 < t) (j : ℕ) :
    j ∈ low d ω δ t ↔ d.energy ω j * t ≤ 5*δ := by
  rw [low, dif_pos ht, Set.Finite.mem_toFinset]
  rfl

theorem mem_low_measurable (δ : ℝ) {t : ℝ} (ht : 0 < t) (j : ℕ) :
    MeasurableSet {ω | j ∈ low d ω δ t} := by
  simp only [mem_low d _ δ ht]
  exact measurableSet_le ((d.mt j).mul_const t) measurable_const

end Critical.Seed
