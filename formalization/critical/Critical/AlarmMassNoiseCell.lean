import Critical.AlarmMassNoise

/-! Spatial integration of the microscopic fourth moment on one
cell. The square of its volume cancels the eighth inverse power of
the microscopic radius. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 780000

private theorem cell_cauchy {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [IsFiniteMeasure μ] {V : ℝ} (hv : 0 < V) (hs : μ.real Set.univ ≤ V)
    {f : Z → ℝ} (hi : Integrable f μ) (hh : Integrable (fun z => f z^2) μ) :
    (∫ z, f z ∂μ)^2 ≤ V * ∫ z, f z^2 ∂μ := by
  let a := (∫ z, f z ∂μ)/V
  have he : a*V = (∫ z, f z ∂μ) := div_mul_cancel₀ _ hv.ne'
  have hb : (∫ z, 2*a*f z ∂μ) ≤ ∫ z, a^2+f z^2 ∂μ := by
    refine integral_mono (hi.const_mul _) ((integrable_const _).add hh) ?_
    intro z
    change 2*a*f z ≤ a^2+f z^2
    linarith only [sq_nonneg (a-f z)]
  rw [integral_const_mul,integral_add (integrable_const _) hh,integral_const,
    smul_eq_mul,← he] at hb
  have hu : V*a^2 ≤ ∫ z, f z^2 ∂μ := by
    linarith only [hb,mul_le_mul_of_nonneg_right hs (sq_nonneg a)]
  rw [← he]
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left hu hv.le)

private theorem volume_bound {Z X : Type} [MeasurableSpace Z] [MeasurableSpace X]
    {μ : Measure Z} [IsFiniteMeasure μ] {ν : Measure X} [IsFiniteMeasure ν]
    {V M B : ℝ} (hv : 0 < V) (hs : ν.real Set.univ ≤ V) (hM : 0 ≤ M)
    {Y : Z → X → ℝ} (hm : Measurable (Function.uncurry Y))
    (he : ∀ z x (n : ℕ), ‖(Y z x)^n‖ ≤ B^n) (hD : ∀ x, (∫ z, (Y z x)^4 ∂μ) ≤ M)
    {T : Z → ℝ} (hI : Integrable T μ) (hT : ∀ z, T z = (∫ x, (Y z x)^2 ∂ν)^2) :
    (∫ z, T z ∂μ) ≤ V^2*M := by
  have hi : Integrable (Function.uncurry fun z x => (Y z x)^4) (μ.prod ν) :=
    memLp_one_iff_integrable.mp (MemLp.of_bound (hm.pow_const 4).aestronglyMeasurable (B^4)
      (.of_forall fun z => he z.1 z.2 4))
  have hu (z) (n : ℕ) : Integrable (fun x => (Y z x)^n) ν :=
    memLp_one_iff_integrable.mp (MemLp.of_bound
      ((hm.comp ((measurable_const (a := z)).prodMk measurable_id)).pow_const n).aestronglyMeasurable
      (B^n) (.of_forall fun x => he z x n))
  have hk : (∫ z, (∫ x, (Y z x)^4 ∂ν) ∂μ) ≤ V*M := by
    rw [integral_integral_swap hi]
    have hh : (∫ x, (∫ z, (Y z x)^4 ∂μ) ∂ν) ≤ ∫ _x, M ∂ν :=
      integral_mono hi.integral_prod_right (integrable_const _)
        hD
    rw [integral_const,smul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hs hM)
  have hk' : (∫ z, V*(∫ x, (Y z x)^4 ∂ν) ∂μ) ≤ V^2*M := by
    rw [integral_const_mul,sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left hk hv.le
  refine (integral_mono hI (hi.integral_prod_left.const_mul V) ?_).trans hk'
  intro z
  change T z ≤ V * ∫ x, (Y z x)^4 ∂ν
  rw [hT]
  have h₄ : Integrable (fun x => ((Y z x)^2)^2) ν := by
    simp_rw [← pow_mul]
    exact hu z 4
  have hh := cell_cauchy hv hs (hu z 2) h₄
  simp_rw [← pow_mul] at hh
  exact hh

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  {B D w : ℝ} (C : ℝ) (b : Cover w) (k : Fin b.n)

theorem slice_power (B : ℝ) (x : FieldSample) :
    ‖slice b k (-initialEffectivePotential B i.strength i.ε C x unitVector)‖^2 =
      ∫ y in site b k, (clipSize i B C x y)^2 := by
  let F := clampedPotential B i.strength i.ε x - ContinuousMap.const UnitTorus (C : ℂ)
  rw [site_integral]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [Lp.coeFn_neg (torusMultiplication F unitVector),
    torusMultiplication_coe F unitVector,unit_ae] with y hn hf hu
  change ‖(-torusMultiplication F unitVector : UnitTorusL2) y‖^2 = _
  rw [hn,Pi.neg_apply,hf,hu,mul_one,norm_neg]
  rfl

theorem noisePrice_nonneg (D : ℝ) : 0 ≤ noisePrice i C D := by
  unfold noisePrice
  exact mul_nonneg (by norm_num) (add_nonneg
    (mul_nonneg (Even.pow_nonneg (by decide : Even 4) _)
      (Even.pow_nonneg (by decide : Even 4) _)) (Even.pow_nonneg (by decide : Even 4) _))

private theorem slice_power_four (B : ℝ) (x : FieldSample) :
    ‖slice b k (-initialEffectivePotential B i.strength i.ε C x unitVector)‖^4 =
      (∫ y in site b k, (clipSize i B C x y)^2)^2 :=
  (pow_mul _ 2 2).trans (congrArg (fun r : ℝ => r^2) (slice_power i C b k B x))

private theorem restricted_univ {X : Type} [MeasurableSpace X] (μ : Measure X) (s : Set X) :
    (μ.restrict s).real Set.univ = μ.real s := by
  rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
  rfl

private theorem pair_comp {Z X Y : Type} [MeasurableSpace Z] [MeasurableSpace X]
    [MeasurableSpace Y] {S : Z → X} {g : X × Y → ℝ} (hs : Measurable S)
    (hg : Measurable g) :
    Measurable (Function.uncurry (fun z y => g (S z,y))) :=
  hg.comp ((hs.comp measurable_fst).prodMk measurable_snd)

private theorem clipped_power (hB : 0 ≤ B) (S : FieldSample) (x : UnitTorus) (n : ℕ) :
    ‖(clipSize i B C S x)^n‖ ≤ (B/i.ε^2+|C|)^n := by
  rw [norm_pow,Real.norm_of_nonneg (show 0 ≤ clipSize i B C S x from norm_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (clipSize_bound i C hB _ _) n

private theorem slice_average {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [IsFiniteMeasure μ] {S : Z → FieldSample} (hs₀ : Measurable S)
    (hw : 0 < w) (hB : 0 ≤ B)
    (hD : ∀ x, (∫ z, (clipSize i B C (S z) x)^4 ∂μ) ≤ noisePrice i C D)
    (hI : Integrable (fun z => ‖slice b k (-initialEffectivePotential B i.strength i.ε
      C (S z) unitVector)‖^4) μ) :
    (∫ z, ‖slice b k (-initialEffectivePotential B i.strength i.ε
      C (S z) unitVector)‖^4 ∂μ) ≤
      ((4*w)^4)^2 * noisePrice i C D := by
  let ν := (volume : Measure UnitTorus).restrict (site b k)
  have hv : 0 < (4*w)^4 := by positivity
  have hs : ν.real Set.univ ≤ (4*w)^4 :=
    (restricted_univ volume (site b k)).trans_le (site_volume b k hw)
  let Y (z) (x) := clipSize i B C (S z) x
  have hm : Measurable (Function.uncurry Y) := pair_comp hs₀ (clipSize_measurable i C B)
  have he (z x) (n : ℕ) : ‖(Y z x)^n‖ ≤ (B/i.ε^2+|C|)^n :=
    clipped_power i C hB (S z) x n
  exact volume_bound (μ := μ) (ν := ν) (Y := Y) (B := B/i.ε^2+|C|) hv hs
    (noisePrice_nonneg i C D) hm he hD hI (fun z => slice_power_four i C b k B (S z))

theorem cell_fourth (hw : 0 < w) (hB : 0 ≤ B)
    (hD : ∀ x, ‖initialNoiseTest φ i.positive x‖ ≤ D/i.ε^2)
    (hI : Integrable (fun z => ‖slice b k (-initialEffectivePotential B i.strength i.ε
      C (m.entry W φ i r 0 z) unitVector)‖^4) (supply P)) :
    (∫ z, ‖slice b k (-initialEffectivePotential B i.strength i.ε
      C (m.entry W φ i r 0 z) unitVector)‖^4 ∂(supply P)) ≤
      ((4*w)^4)^2 * noisePrice i C D := by
  exact slice_average i C b k (m.entry_measurable W φ i r 0) hw hB
    (tape_clipSize W φ i m r C hB hD) hI

end Critical.Shield.Alarm.Mass
