import Critical.ContactClusterBound

/-! Spatial clustering on the original restored path. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm


variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ)

open Topology RealAxis.HeatSymbol


open Stay.Source.EndpointKernel Cluster

theorem quarter_centered (u : SectionAt r) :
    let j := u.k-1
    let T := m.restoredTape W φ p.i r j
    let y := m.tapeContact W φ q p r h ht hp hd u j
    let b := m.physicalContact W φ q p r h u ht hp hd
    b.originDensity (Seed.product P) (le_refl (1/4:ℝ)) =
      centeredRead (Seed.product P) T (y.rawKernel (le_refl (1/4:ℝ))) ∘ T := by
  intro j T y b
  have he (z : ℕ → Ω) (e : Edge) : y.rawKernel (le_refl (1/4:ℝ)) (T z) e =
      b.rawKernel (le_refl (1/4:ℝ)) z e := m.tape_reading W φ q p r h ht hp hd u z e.1 e.2
  funext z e
  simp only [Contact.originDensity,Contact.kernelAverage,Function.comp_apply,centeredRead,he]

theorem quarter_clusters (hprof : m.Profiles) :
    ∃ b M : ℝ, 0 < b ∧ 0 ≤ M ∧ ∀ᶠ N in atTop,
    ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (u : SectionAt r),
      let y := m.physicalContact W φ q p r h u ht hp hd
      Clusters (Seed.product P) (y.originDensity (Seed.product P) (le_refl (1/4:ℝ)))
        (Real.sqrt y.S) b M := by
  obtain ⟨A,C,c,hA,hC,hc,h⟩ := m.quarter_locality W φ q (L := L) (B := B) hprof
  have hs := Slots.span_pos (Fin 4)
  have hu := Slots.prefactor_nonneg (Fin 4) A c
  refine ⟨c/Slots.span (Fin 4)/(7*254),Slots.prefactor (Fin 4) A c*(2*C)^4,
    by positivity,by positivity,?_⟩
  filter_upwards [h] with N hN
  intro p r h ht hp hd u y
  let j := u.k-1
  let T := m.restoredTape W φ p.i r j
  obtain ⟨ha,hk⟩ := hN p r h ht hp hd u
  have hv : SpatialSplit (Seed.product P : Measure (ℕ → Ω)) T (A*Real.sqrt y.S) := by
    intro I _ l x R hr hle
    exact m.spatial_split W φ p.i r j (prior_index W φ q p r h u) l x hr (ha.trans hle)
  rw [m.quarter_centered W φ q p r h ht hp hd u]
  exact hk.clusters (Seed.product P) T (Real.sqrt_pos.mpr y.positive) hc hC.le
    (zero_lt_one.trans_le hA) (m.restoredTape_meas W φ p.i r j) hv

end Critical.Shield.Method
