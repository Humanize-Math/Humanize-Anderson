import Critical.OuterNoise
import Critical.TangentStartIntegral

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartVectorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartVectorTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)


open Function
variable {p₀ : ℕ}

def density (f : H) := (ν).withDensity (fun x => ENNReal.ofReal (‖f x‖^2))

instance (f : H) : IsFiniteMeasure (density f) :=
  isFiniteMeasure_withDensity_ofReal ((memLp_two_iff_integrable_sq_norm
    (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)).hasFiniteIntegral

theorem density_apply (f : H) (u : UnitTorus → ℝ) :
    (∫ x, u x ∂density f) = ∫ x, ‖f x‖^2 * u x := by
  rw [density,integral_withDensity_eq_integral_toReal_smul₀
    (((Lp.memLp f).aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun x => by
    simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul])

theorem density_mass (f : H) : (density f).real Set.univ = ‖f‖^2 := by
  simpa only [integral_const,smul_eq_mul,mul_one,complexL2_integral_norm_sq]
    using density_apply f (fun _ => 1)

theorem density_multiply (f : H) (U : C(UnitTorus,ℂ)) :
    ‖torusMultiplication U f‖^2 = ∫ x, ‖U x‖^2 ∂density f := by
  rw [density_apply,← complexL2_integral_norm_sq]
  apply integral_congr_ae
  filter_upwards [torusMultiplication_coe U f] with x hx
  rw [hx,norm_mul,mul_pow,mul_comm]

theorem vector_moment (U : Ω → C(UnitTorus,ℂ)) (hm : Measurable U) (hp : 0 < p₀)
    (hb : 0 ≤ B) (h : ∀ x, eLpNorm (fun z => U z x) ((2*p₀:ℕ):ℝ≥0∞) μ ≤ ENNReal.ofReal B)
    (f : H) :
    eLpNorm (fun z => torusMultiplication (U z) f) ((2*p₀:ℕ):ℝ≥0∞) μ ≤
      ENNReal.ofReal (B*‖f‖) := by
  rw [← sq_lp (by positivity)]
  let F (z : Ω) (x : UnitTorus) := ‖U z x‖^2
  have hf : Measurable (uncurry F) := by
    have hc : Continuous (fun p : C(UnitTorus,ℂ) × UnitTorus => p.1 p.2) := continuous_eval
    exact (hc.measurable.comp ((hm.comp measurable_fst).prodMk measurable_snd)).norm.pow_const _
  have hx z : ∃ d : ℝ, ∀ x, F z x ≤ d :=
    ⟨‖U z‖^2,fun x => pow_le_pow_left₀ (norm_nonneg _) ((U z).norm_coe_le_norm x) _⟩
  have hu := integrate (P := P) (density f) F hf (fun _ _ => sq_nonneg _) (sq_nonneg B) hx hp
    (fun x => (sq_lp hb).mpr (h x))
  rw [density_mass,mul_comm,← mul_pow] at hu
  simp_rw [density_multiply]
  exact hu

end Critical.Trajectory.FirstContact.Outer.Start
