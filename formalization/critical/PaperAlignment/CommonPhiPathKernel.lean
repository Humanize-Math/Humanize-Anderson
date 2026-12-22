import PaperAlignment.CommonPhiPoints

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPathKernelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Gₐ : KineticMatrix} (hₐ : matrixCube Gₐ (1/8))
  (s : ℝ) {σ : ℝ} (hσ : 0 < σ) (hu : σ < 1/32)
open Method.Vary Tangent.Even
open Method.Vary.Gauge.Shot (energy)
namespace PointKernel
variable {Z : Type} [MeasurableSpace Z]
open scoped ContinuousMap ENNReal

/-- Each heat kernel evaluation on the compact torus is bounded uniformly in
both centers by the operator norm. No uniformity in the time is needed. -/
theorem entry_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Operator) (x : UnitTorus × UnitTorus),
      ‖entry hₐ s hσ hu T x‖ ≤ C * ‖T‖ := by
  let L := left hₐ s hσ hu
  let H : C(UnitTorus,_) := ⟨physicalHeatVector (L:=1) (pos s hσ),
    continuous_physicalHeatVector _⟩
  let t := (((time s)^3 : ℝ):ℂ)
  refine ⟨‖t‖ * ‖H‖^2 * ‖L‖^2,by positivity,?_⟩
  intro T x
  change ‖t * ⟪H x.1,(L*T*L) (H x.2)⟫_ℂ‖ ≤ _
  rw [norm_mul]
  have hb : ‖L*T*L‖ ≤ ‖L‖*‖T‖*‖L‖ := (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  calc
    _ ≤ ‖t‖ * (‖H‖ * (‖L‖*‖T‖*‖L‖ * ‖H‖)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_inner_le_norm _ _).trans (mul_le_mul (H.norm_coe_le_norm _) ?_
        (norm_nonneg _) (norm_nonneg _))
      exact ((L*T*L).le_opNorm _).trans
        (mul_le_mul hb (H.norm_coe_le_norm _) (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- Domination is sufficient for the supremum, even before proving
strong measurability on any good event. -/
theorem entry_sup_finite {ν : Measure Z} {T : Z → Operator} {f : Z → ℝ}
    (hf : MemLp f 128 ν) (hb : ∀ᵐ z ∂ν, ‖T z‖ ≤ f z) :
    (⨆ y, eLpNorm (fun z => entry hₐ s hσ hu (T z) y) 128 ν) ≠ ⊤ := by
  obtain ⟨C,hC,hb'⟩ := entry_bound hₐ s hσ hu
  refine ne_of_lt (lt_of_le_of_lt (iSup_le fun y => ?_) (hf.const_mul C).2)
  apply eLpNorm_mono_ae
  filter_upwards [hb] with z hz
  exact ((hb' _ _).trans (mul_le_mul_of_nonneg_left hz hC)).trans (le_abs_self _)

end PointKernel
end Critical.Shield.Prescribed
