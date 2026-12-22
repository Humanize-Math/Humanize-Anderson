import PaperAlignment.ShapeCanonical
import PaperAlignment.SingleMass
import PaperAlignment.ShapeOverlap

/-! No matrix, shape comparison or parameter-estimation hypothesis.
At a known coupling the sample identifies the mass. Even at unknown
different couplings, any failures of singularity must be parallel. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

open Single

theorem physical_mass :
    ∀ᶠ j in atTop, ∀ u, ReadsMass (laws φ W u)
      (massReadout j) (fun k => Single.calibration (laws φ W) massReadout j k u) := by
  filter_upwards [massone (shift := id) (family φ W)] with j hj u m
  exact (hj u m).2

theorem physical_mass_orders :
    ∀ᶠ j in atTop, ∀ (u t : ℝ), 0 < t →
      ReadsMass (fun m => orderLaw t (laws φ W u m)) (fun k => waveIn t (massReadout j k))
        (fun k => Single.calibration (laws φ W) massReadout j k u) := by
  filter_upwards [physical_mass (φ := φ) (W := W)] with j hj u t ht
  exact (hj u).orders (fun k => (massReadout_continuous j k).measurable)
    (fun m => ((family φ W u).support m).mono fun _ h => h.2 t ht)

theorem mass_recover {ν : ℝ → Law} {J : ℕ → Fourier → ℝ} {a : ℕ → ℝ}
    (h : ReadsMass ν J a) (hj : ∀ k, Measurable (J k)) :
    (∃ g : Fourier → ℝ, Measurable g ∧ ∀ m, ∀ᵐ x ∂(ν m : Measure Fourier), g x = m) ∧
    ∀ m n : ℝ, m ≠ n → (ν m : Measure Fourier) ⟂ₘ (ν n : Measure Fourier) := by
  refine ⟨⟨readLimit (fun k x => J k x - a k),
    measurable_readLimit (fun k => (hj k).sub measurable_const),
    fun m => (h m).mono fun _ hx => readLimit_eq hx⟩,?_⟩
  intro m n hne
  by_contra hn
  have he := overlap_limit hj h h hn
  simp only [sub_self] at he
  exact hne (sub_eq_zero.mp (tendsto_nhds_unique he tendsto_const_nhds))

theorem fixed_mass (u : ℝ) :
    (∃ g : Fourier → ℝ, Measurable g ∧
      ∀ m, ∀ᵐ x ∂(laws φ W u m : Measure Fourier), g x = m) ∧
    ∀ m n : ℝ, m ≠ n → (laws φ W u m : Measure Fourier) ⟂ₘ (laws φ W u n : Measure Fourier) := by
  obtain ⟨j,hj⟩ := (physical_mass (φ := φ) (W := W)).exists
  exact mass_recover (hj u) (fun k => (massReadout_continuous j k).measurable)

theorem fixed_orders (u : ℝ) {t : ℝ} (ht : 0 < t) :
    (∃ g : Fourier → ℝ, Measurable g ∧
      ∀ m, ∀ᵐ x ∂(orderLaw t (laws φ W u m) : Measure Fourier), g x = m) ∧
    ∀ m n : ℝ, m ≠ n →
      (orderLaw t (laws φ W u m) : Measure Fourier) ⟂ₘ
      (orderLaw t (laws φ W u n) : Measure Fourier) := by
  obtain ⟨j,hj⟩ := (physical_mass_orders (φ := φ) (W := W)).exists
  exact mass_recover (hj u t ht)
    (fun k => measurable_waveIn t (massReadout_continuous j k).measurable)

theorem parallel_orders {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} {V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y)}
    (u v : ℝ) : ∃ c : ℝ, ∀ m n : ℝ, m-n ≠ c → ∀ t : ℝ, 0 < t →
      (orderLaw t (laws φ W u m) : Measure Fourier) ⟂ₘ
      (orderLaw t (laws ψ V v n) : Measure Fourier) := by
  obtain ⟨j,hj,hj'⟩ := ((physical_mass_orders (φ := φ) (W := W)).and
    (physical_mass_orders (φ := ψ) (W := V))).exists
  refine ⟨limUnder atTop (fun k => Single.calibration (laws ψ V) massReadout j k v -
    Single.calibration (laws φ W) massReadout j k u),?_⟩
  intro m n h t ht
  by_contra hn
  exact h (overlap_limit (fun k => measurable_waveIn t (massReadout_continuous j k).measurable)
    (hj u t ht) (hj' v t ht) hn).limUnder_eq.symm

end Critical.Shape
