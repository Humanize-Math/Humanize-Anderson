import PaperAlignment.CommonPhiLocalCover

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLocalGaussianFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace LocalSeed

open scoped ENNReal

theorem local_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε R B K : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hR : 0 ≤ R) (hB₀ : 0 ≤ B) (hK₀ : 0 ≤ K) (hClear : ε * (2 * (R + 3)) < 1)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {φ : Coordinates 4 → ℝ} (hφ : Measurable φ) (hSupport : ∀ z, R < ‖z‖ → φ z = 0)
    (hB : ∀ z, |φ z| ≤ B) (hK : ∀ z w, |φ z - φ w| ≤ K * dist z w)
    (ξ : UnitTorus → Ω → ℝ) (hCont : ∀ ω, Continuous (fun z ↦ ξ z ω))
    (hEval : ∀ z, ξ z =ᵐ[P] W.evaluate (microscopicNoiseTest hε hR hφ hSupport hB z))
    (u : ℝ) (hu : 1 ≤ u) (x : UnitTorus) {r : ℝ} (hr : 0 ≤ r) :
    P {ω | ∃ z, dist z x ≤ r*ε ∧
        66 * (physicalNoiseScale R B K / ε ^ 2) * u < |ξ z ω|} ≤
      ENNReal.ofReal ((2*r+2) ^ 4 * (1026 * Real.exp (-(u ^ 2)))) := by
  let S := physicalNoiseScale R B K / ε ^ 2
  have hS : 0 < S := div_pos (physicalNoiseScale_pos hR hB₀ hK₀) (sq_pos_of_pos hε)
  let lift (z : Coordinates 4) := ξ (torusProjection4 1 z)
  have hProj : Continuous (torusProjection4 1) :=
    continuous_pi fun i ↦ QuotientAddGroup.continuous_mk.comp (continuous_apply i)
  have hClear' : 3 * ε + ε * R < (1 : ℝ) / 2 := by nlinarith only [hClear]
  obtain ⟨hNorm, hDiff⟩ := physicalPeriodicNoiseTest_bounds (L := 1) le_rfl hε hR hB₀ hK₀
    hClear' hφ hSupport hB hK
  let J := Fin 4 → Fin ⌈2*r+1⌉₊
  let Bad (k : J) : Set Ω := {ω | ∃ z ∈ noiseCell4 (fun i ↦ left x r ε i + ε * (k i : ℕ)) ε,
    66 * S * u < |lift z ω|}
  have hLocal (k : J) : P (Bad k) ≤ ENNReal.ofReal (1026 * Real.exp (-(u ^ 2))) :=
    W.noiseCell4_abs_gaussian_tail (fun z ↦ microscopicNoiseTest hε hR hφ hSupport hB
      (torusProjection4 1 z)) lift (fun z ↦ hEval (torusProjection4 1 z))
      (fun ω ↦ (hCont ω).comp hProj) hε hS hu hNorm
      (fun z w hzw ↦ hDiff z w hzw.le) _
  have hCover : {ω | ∃ z, dist z x ≤ r*ε ∧ 66 * S * u < |ξ z ω|} ⊆ ⋃ k, Bad k := by
    rintro ω ⟨z,hz,hz'⟩
    obtain ⟨k,y,hy,hy'⟩ := cover hr hε hz
    refine mem_iUnion.mpr ⟨k,y,hy,?_⟩
    simpa only [lift,hy'] using hz'
  calc
    _ ≤ P (⋃ k, Bad k) := measure_mono hCover
    _ ≤ ∑ k : J, P (Bad k) := measure_iUnion_fintype_le P Bad
    _ ≤ ∑ _ : J, ENNReal.ofReal (1026 * Real.exp (-(u ^ 2))) :=
      Finset.sum_le_sum fun k _ ↦ hLocal k
    _ = ENNReal.ofReal ((Fintype.card J : ℝ) * (1026 * Real.exp (-(u ^ 2)))) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        ENNReal.ofReal_mul (show 0 ≤ (Fintype.card J : ℝ) by positivity),
        ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (count hr) (by positivity))

end LocalSeed
end PhiPlane
end Critical.Shield.Prescribed
