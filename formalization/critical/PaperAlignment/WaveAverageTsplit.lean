import PaperAlignment.SingleRecord
import Critical.ContactClusterBound

/-! The restored tape and the tape on the enlarged sample space have
the same law. Spatial independence therefore holds on either source. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact ProbabilityTheory
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Stay.Source.EndpointKernel Cluster
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : ProbabilityMeasure Ω} {Q : ProbabilityMeasure Ξ}
  {j : ℕ} {N β w A C c B : ℝ} {a : Setup β}
  {K : Tape j → Edge → ℂ}

theorem split_transfer {U : Ω → Tape j} {T : Ξ → Tape j}
    (hu : Measurable U) (ht : Measurable T)
    (he : (P : Measure Ω).map U = (Q : Measure Ξ).map T)
    (hs : SpatialSplit (P : Measure Ω) U w) : SpatialSplit (Q : Measure Ξ) T w := by
  intro I _ L x R hr hw hd F hf
  let G (J : Set I) (z : Tape j) := fun i : J => F i.1 (Alarm.splice (x i.1) R R z)
  have hg (J : Set I) : Measurable (G J) :=
    measurable_pi_lambda _ fun i => (hf _).comp (Alarm.measurable_splice _ _ _)
  let J := (L : Set I)
  have h : IndepFun (G J ∘ U) (G Jᶜ ∘ U) (P : Measure Ω) := hs L x hr hw hd F hf
  change IndepFun (G J ∘ T) (G Jᶜ ∘ T) (Q : Measure Ξ)
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro l r hl hr'
  have heq (s : Set (Tape j)) (hs : MeasurableSet s) :
      (Q : Measure Ξ) (T ⁻¹' s) = (P : Measure Ω) (U ⁻¹' s) := by
    rw [← Measure.map_apply ht hs,← he,Measure.map_apply hu hs]
  simp only [Set.preimage_comp,← Set.preimage_inter]
  rw [heq _ (((hg J) hl).inter ((hg Jᶜ) hr')),heq _ ((hg J) hl),heq _ ((hg Jᶜ) hr')]
  exact h l r hl hr'

theorem split_supply (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method a) (i : Cutoff)
    {τ : ℝ} (r : Mesh a N τ) (hj : j < r.k) (hh : m.padding φ i r j ≤ w) :
    SpatialSplit (supply P) (m.data W φ i r j) w := by
  refine split_transfer (P:=Seed.product P) (Q:=Shield.law P)
    (m.restoredTape_meas W φ i r j) (m.data_measurable W φ i r j)
    (m.restore_law W φ i r j) ?_
  intro I _ L x R hr hw
  exact m.spatial_split W φ i r j hj L x hr (hh.trans hw)

end Critical.Shield.Reset.Comparison
end
