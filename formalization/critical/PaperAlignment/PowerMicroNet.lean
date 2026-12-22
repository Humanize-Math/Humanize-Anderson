import PaperAlignment.PowerMicroLip
import FixedMass.InitialTruncation
import PAM4D.NoiseCells

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Micro
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 110000
open Alarm.OffBall Tangent.Even Tangent.Even.Pieces

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
   {P : ProbabilityMeasure Ω} (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
   {ε ρ : ℝ} {D : Set UnitTorus} {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open private noiseGridPoint noiseGridPoint_cover noiseGrid_card from PAM4D.NoiseContinuousVersion
open private unitTorus_cell_count from FixedMass.InitialTruncation

theorem cut_version {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {test : UnitTorus → RealTorusL2} {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ x y, ‖test x - test y‖ ≤ C * dist x y) :
    ∃ ξ : UnitTorus → Ω → ℝ, Measurable (Function.uncurry ξ) ∧
      (∀ x, ξ x =ᵐ[P] W.evaluate (test x)) ∧ ∀ ω, Continuous (fun x ↦ ξ x ω) := by
  classical
  obtain ⟨Z,hZ,hVersion,hCont⟩ :=
    W.continuous_version_of_geometric_nets hC (by norm_num : (0:ℝ) < 2*1) hLip
      (noiseGridPoint 1) (noiseGridPoint_cover 1) noiseGrid_card
  obtain ⟨N, hN, hNM, hNN⟩ := exists_measurable_superset_of_null (ae_iff.mp hCont)
  let ξ (x : UnitTorus) (ω : Ω) := if ω ∈ N then 0 else Z (x, ω)
  have hOff : ∀ᵐ ω ∂P, ω ∉ N := ae_iff.mpr (by simpa only [not_not] using hNN)
  have hξ : Measurable (Function.uncurry ξ) := by
    change Measurable (fun z : UnitTorus × Ω ↦ if z.2 ∈ N then (0 : ℝ) else Z z)
    exact Measurable.ite (measurable_snd hNM) measurable_const hZ
  refine ⟨ξ, hξ, ?_, ?_⟩
  · intro x
    filter_upwards [hOff, hVersion x] with ω hw hv
    simpa only [ξ, if_neg hw] using hv
  · intro ω
    by_cases h : ω ∈ N
    · simpa only [ξ, if_pos h] using (continuous_const : Continuous (fun _ : UnitTorus ↦ (0 : ℝ)))
    · have hcont : Continuous (fun x : UnitTorus ↦ Z (x, ω)) := by
        by_contra hb
        exact h (hN hb)
      simpa only [ξ, if_neg h] using hcont

theorem projection_dist_le (x y : Coordinates 4) :
    dist (torusProjection4 1 x) (torusProjection4 1 y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← torusProjection4_sub,pi_norm_le_iff_of_nonempty]
  exact fun i => (show ‖torusProjection4 1 (x-y) i‖ ≤ ‖(x-y) i‖ from
    QuotientAddGroup.norm_mk_le_norm).trans (norm_le_pi_norm _ _)

theorem cut_sup_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {test : UnitTorus → RealTorusL2} {ξ : UnitTorus → Ω → ℝ}
    (hEval : ∀ x, ξ x =ᵐ[P] W.evaluate (test x)) (hCont : ∀ ω, Continuous (fun x ↦ ξ x ω))
    {S u : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hS : 0 < S) (hu : 1 ≤ u)
    (hNorm : ∀ x, ‖test x‖ ≤ S) (hLip : ∀ x y, ‖test x - test y‖ ≤ S/(3*ε) * dist x y) :
    P {ω | ∃ z, 66 * S * u < |ξ z ω|} ≤
      ENNReal.ofReal ((2 / ε) ^ 4 * (1026 * Real.exp (-(u ^ 2)))) := by
  let lift (z : Coordinates 4) := ξ (torusProjection4 1 z)
  have hProj : Continuous (torusProjection4 1) :=
    continuous_pi fun i ↦ QuotientAddGroup.continuous_mk.comp (continuous_apply i)
  let J := Fin 4 → Fin ⌈(1 : ℝ) / ε⌉₊
  let Bad (k : J) : Set Ω := {ω | ∃ z ∈ noiseCell4 (fun i ↦ ε * (k i : ℕ)) ε,
    66 * S * u < |lift z ω|}
  have hLocal (k : J) : P (Bad k) ≤ ENNReal.ofReal (1026 * Real.exp (-(u ^ 2))) :=
    W.noiseCell4_abs_gaussian_tail (fun z => test (torusProjection4 1 z))
      lift (fun z => hEval (torusProjection4 1 z))
      (fun ω => (hCont ω).comp hProj) hε hS hu (fun _ => hNorm _)
      (fun z w _ => (hLip _ _).trans (mul_le_mul_of_nonneg_left (projection_dist_le z w) (by positivity))) _
  have hCover : {ω | ∃ z, 66 * S * u < |ξ z ω|} ⊆ ⋃ k, Bad k := by
    rintro ω ⟨z, hz⟩
    have hRmem : torusRepresentative4 1 z ∈ periodCell 1 := by
      rw [periodCell_eq_pi (by norm_num : (0 : ℝ) < 1)]
      exact mem_pi.mpr fun j _ ↦ by
        simpa only [torusRepresentative4, zero_add] using (AddCircle.measurableEquivIco 1 0 (z j)).2
    obtain ⟨k, hk⟩ := exists_mem_noiseCell4_period hε (by norm_num : (0 : ℝ) < 1)
      (torusRepresentative4 1 z) hRmem
    refine mem_iUnion.mpr ⟨k, _, hk, ?_⟩
    simpa only [lift, torusProjection4_representative] using hz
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
      (mul_le_mul_of_nonneg_right (unitTorus_cell_count hε hε₁) (by positivity))

end Critical.Shield.Method.Vary.Gauge.Board.Micro
end
