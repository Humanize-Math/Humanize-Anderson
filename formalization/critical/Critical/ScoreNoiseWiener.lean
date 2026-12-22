import FixedMass.PhysicalCoupledRegionalLinearProbe
import PAM4D.NoiseLinear
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# A jointly measurable version of the Wiener pairing

Freeze the past before evaluating an unpredictable fresh coordinate.
The exceptional null set can depend on the deterministic test. No sample
is assumed to be a bounded functional on all of real L².
-/
noncomputable section
namespace Critical.ScoreNoise
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass ENNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 220000

scoped instance : MeasurableSpace RealTorusL2 := borel RealTorusL2
scoped instance : BorelSpace RealTorusL2 := ⟨rfl⟩
scoped instance : SecondCountableTopology RealTorusL2 := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact Lp.SecondCountableTopology

section
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [Nonempty E]

private theorem approximation (E : Type*) [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [Nonempty E] :
    ∃ a : ℕ → E → ℕ, (∀ n, Measurable (a n)) ∧
      ∀ n f, dist f (TopologicalSpace.denseSeq E (a n f)) ≤ (1/2:ℝ)^n := by
  classical
  let e := TopologicalSpace.denseSeq E
  let p (n : ℕ) (f : E) (j : ℕ) := dist f (e j) < (1/2:ℝ)^n
  have hp (n) (f) : ∃ j, p n f j :=
    (TopologicalSpace.denseRange_denseSeq E).exists_dist_lt f (by positivity)
  refine ⟨fun n f => Nat.find (hp n f), fun n =>
    measurable_find (hp n) (fun _ => Metric.isOpen_ball.measurableSet),?_⟩
  intro n f
  exact (Nat.find_spec (hp n f) : dist f (e _) < (1/2:ℝ)^n).le

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
private theorem generic_version
    (Y : E → Ω → ℝ) (my : ∀ f, Measurable (Y f))
    (hy : ∀ f g, Integrable (fun ω => (Y f ω-Y g ω)^2) P ∧
      (∫ ω, (Y f ω-Y g ω)^2 ∂P) = dist g f ^ 2) :
    ∃ V : E → Ω → ℝ, Measurable (Function.uncurry V) ∧
      ∀ f, V f =ᵐ[P] Y f := by
  obtain ⟨a,ma,ha⟩ := approximation E
  let e := TopologicalSpace.denseSeq E
  let b (n : ℕ) (z : E × Ω) := Y (e (a n z.1)) z.2
  have mb (n) : Measurable (b n) := by
    have h : Measurable (fun z : Ω × ℕ => Y (e z.2) z.1) :=
      measurable_from_prod_countable (fun j => my (e j))
    exact h.comp (measurable_snd.prodMk ((ma n).comp measurable_fst))
  refine ⟨fun f ω => limUnder atTop (fun n => b n (f,ω)),
    (StronglyMeasurable.limUnder (l := atTop) (f := b)
      (fun n => (mb n).stronglyMeasurable)).measurable,?_⟩
  intro f
  let F (n : ℕ) (ω : Ω) := ENNReal.ofReal ((b n (f,ω) - Y f ω)^2)
  have mf (n) : Measurable (F n) :=
    (((my (e (a n f))).sub (my f)).pow_const 2).ennreal_ofReal
  have hf (n : ℕ) : (∫⁻ ω, F n ω ∂P) ≤ ENNReal.ofReal ((1/2:ℝ)^n) := by
    obtain ⟨hi,he⟩ := hy (e (a n f)) f
    unfold F b
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => sq_nonneg _),he]
    apply ENNReal.ofReal_le_ofReal
    refine (pow_le_pow_left₀ dist_nonneg (ha n f) 2).trans ?_
    exact pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by decide)
  have ht : (∫⁻ ω, ∑' n, F n ω ∂P) ≠ ⊤ := by
    rw [lintegral_tsum (fun n => (mf n).aemeasurable)]
    apply ne_of_lt
    refine (ENNReal.tsum_le_tsum hf).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum mf) ht] with ω hω
  have hs : Summable (fun n => (b n (f,ω) - Y f ω)^2) := by
    simpa only [F, ENNReal.toReal_ofReal (sq_nonneg _)] using
      ENNReal.summable_toReal (f := fun n => F n ω) hω.ne
  have h := hs.tendsto_atTop_zero.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h
  have hu : Tendsto (fun n => b n (f,ω)) atTop (𝓝 (Y f ω)) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using h)
  exact hu.limUnder_eq

end

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)

theorem joint_version :
    ∃ V : RealTorusL2 → Ω → ℝ, Measurable (Function.uncurry V) ∧
      ∀ f, V f =ᵐ[P] W.evaluate f := by
  refine generic_version W.evaluate W.measurable_evaluate (fun f g => ?_)
  rw [dist_comm,dist_eq_norm]
  exact W.square_increment f g

def pair : RealTorusL2 → Ω → ℝ := (joint_version W).choose

theorem pair_measurable : Measurable (Function.uncurry (pair W)) :=
  (joint_version W).choose_spec.1

theorem pair_ae (f : RealTorusL2) : pair W f =ᵐ[P] W.evaluate f :=
  (joint_version W).choose_spec.2 f

end Critical.ScoreNoise
