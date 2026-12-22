import Critical.Bernoulli
import Critical.TraceOverlap
import Critical.Predictable

/-!
# The scalar insertion comparison (extralift), §§5, 14

At a real anchor we use the collar estimate and the two local Q averages.
We average over the coordinate with the mask fixed and charge the exceptional
probability under the joint law. A single refresh per site then reduces the
main term to overlapping L² masses of the same reference solution. Finally
we integrate the Bernoulli derivative and telescope over scales.
-/
noncomputable section
namespace Critical.Readout
open PAM4D FixedMass MeasureTheory ProbabilityTheory Finset Function RealAverage
open scoped FixedMass NNReal
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

namespace ExtraLift

/-- The data used at a good anchor. The multiplier g is the activated
local squared norm, fixed during the displacement. The constant c includes
the cost of returning from cell units. -/
structure Collar (J : ℝ → ℝ) (t h g A : ℝ) where
  Q₀ : ℝ → UnitTorusOperator
  Q₁ : ℝ → UnitTorusOperator
  c : ℝ
  H : ℝ
  a : ℝ
  positive : 0 ≤ c
  integrable₀ : IntegrableOn (fun u => ‖Q₀ u‖) (Set.Ioc 0 h)
  integrable₁ : IntegrableOn (fun u => ‖Q₁ u‖) (Set.Ioc 0 h)
  qave₀ : (∫ u in Set.Ioc 0 h, ‖Q₀ u‖) ≤ h*a
  qave₁ : (∫ u in Set.Ioc 0 h, ‖Q₁ u‖) ≤ h*a
  pair : ∀ᵐ u ∂(volume.restrict (Set.Ioc 0 h)),
    J (t+u) ≤ c*g*(H^3 + ‖Q₀ u‖ + ‖Q₁ u‖)
  scale : 2*c*(H^3 + 2*a) ≤ A

theorem Collar.bound {J : ℝ → ℝ} {t h g A M : ℝ} (p : Collar J t h g A)
    (hh : 0 < h) (hg : 0 ≤ g) (hm : Measurable J)
    (hb : ∀ t, J t ∈ Set.Icc (0:ℝ) M) :
    2/h * forward h J t ≤ A*g := by
  have hi : IntegrableOn (fun u : ℝ => J (t+u)) (Set.Ioc 0 h) :=
    (integrable_const M).mono' (hm.comp (measurable_const.add measurable_id)).aestronglyMeasurable
      (.of_forall fun u => by rw [Real.norm_of_nonneg (hb _).1]; exact (hb _).2)
  have hc : IntegrableOn (fun _ => p.H^3) (Set.Ioc (0:ℝ) h) := integrable_const _
  have h₀ := p.integrable₀
  have h₁ := p.integrable₁
  have he := integral_mono_ae hi (((hc.add h₀).add h₁).const_mul (p.c*g)) p.pair
  rw [integral_const_mul,integral_add' (hc.add h₀) h₁,integral_add' hc h₀,
    setIntegral_const,Real.volume_real_Ioc_of_le hh.le,sub_zero,smul_eq_mul] at he
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2/h)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl p.qave₀) p.qave₁) (mul_nonneg p.positive hg))
    (by positivity : 0 ≤ 2/h)).trans ?_
  calc
    _ = 2*p.c*(p.H^3 + 2*p.a)*g := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right p.scale hg

/-- A fixed-mask real coordinate and its unshifted history law. The map
π returns the anchor to the source of the refresh coupling. The scalar
entry J is signed, and the density estimate is applied to its modulus. -/
structure Site {S : Type} [MeasurableSpace S] (η : ProbabilityMeasure S)
    (cost : ℝ) (g : S → ℝ) (A err : ℝ) where
  X : Type
  [space : MeasurableSpace X]
  μ : Measure X
  finite : SFinite μ
  P : X → ℝ → ℝ
  ν : ProbabilityMeasure (X × ℝ)
  joint : (ν : Measure (X × ℝ)) =
    (μ.prod volume).withDensity (fun z => ENNReal.ofReal (P z.1 z.2))
  density_measurable : Measurable (uncurry P)
  density_nonneg : ∀ x t, 0 ≤ P x t
  n : ℕ
  filtration : Filtration ℕ (inferInstance : MeasurableSpace (X × ℝ))
  Y : ℕ → X × ℝ → ℝ
  U : ℕ → X × ℝ → ℝ≥0
  B : ℝ≥0
  increments : Predictable.Increments (ν : Measure (X × ℝ)) n filtration Y U
  variance : ∀ᵐ z ∂(ν : Measure (X × ℝ)), Predictable.variance U n z ≤ (B:ℝ)
  primitive : ∀ᵐ x ∂μ, ∀ a b, a ≤ b →
    P x b - P x a = ∫ t in Set.Ioc a b, P x t * Predictable.total Y n (x,t)
  π : X × ℝ → S
  map_measurable : Measurable π
  push : (ν : Measure (X × ℝ)).map π = (η : Measure S)
  J : X → ℝ → ℝ
  bad : Set (X × ℝ)
  M : ℝ
  h : ℝ
  D : ℝ
  L : ℝ
  positive : 0 < h
  nonnegative : 0 ≤ M
  size : h*D ≤ 1
  cutoff : 0 ≤ D
  threshold : 2*(B:ℝ)+L+1 ≤ D
  measurable : Measurable (uncurry J)
  crude : ∀ x t, |J x t| ≤ M
  source : cost = ∫ z, J z.1 z.2 ∂(ν : Measure (X × ℝ))
  exception : MeasurableSet bad
  good : ∀ᵐ z ∂(ν : Measure (X × ℝ)), z ∉ bad →
    Nonempty (Collar (fun u => |J z.1 u|) z.2 h (g (π z)) A)
  total : 2*M*(ν : Measure (X × ℝ)).real bad + h*M*Real.exp (-L) ≤ err

namespace Site
variable {S : Type} [MeasurableSpace S] {η : ProbabilityMeasure S}
    {cost : ℝ} {g : S → ℝ} {A err : ℝ} (b : Site η cost g A err)

private theorem weighted (f : b.X × ℝ → ℝ) (hf : Integrable f b.ν.val) :
    (∫ z, f z ∂b.ν.val) =
      ∫ x, ∫ t, b.P x t * f (x,t) ∂volume ∂b.μ := by
  letI := b.space
  letI := b.finite
  have hm := b.density_measurable.ennreal_ofReal
  have hn (z : b.X × ℝ) : 0 ≤ uncurry b.P z := b.density_nonneg z.1 z.2
  have he : b.ν.val = (b.μ.prod volume).withDensity
    (fun z => ENNReal.ofReal (uncurry b.P z)) := b.joint
  rw [he] at hf ⊢
  rw [integrable_withDensity_iff_integrable_smul' hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hf
  rw [integral_withDensity_eq_integral_toReal_smul hm (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul] at hf ⊢
  exact integral_prod _ hf

include b in
theorem bound (ha : 0 ≤ A) (hm : Measurable g) (hg : ∀ z, 0 ≤ g z)
    (hi : Integrable g (η : Measure S)) :
    |cost| ≤ A * (∫ z, g z ∂(η : Measure S)) + err := by
  letI := b.space
  letI := b.finite
  let ν := (b.ν : Measure (b.X × ℝ))
  let J (x : b.X) (t : ℝ) := |b.J x t|
  let K (z : b.X × ℝ) := forward b.h (J z.1) z.2
  let U := b.bad.indicator (fun _ => (1:ℝ))
  have hp := b.positive
  have hM := b.nonnegative
  have hj : Measurable (uncurry J) := b.measurable.abs
  have hb (x : b.X) (t : ℝ) : J x t ∈ Set.Icc 0 b.M := ⟨abs_nonneg _,b.crude _ _⟩
  have hj' (x : b.X) : Measurable (J x) :=
    hj.comp ((measurable_const (a := x)).prodMk measurable_id)
  have hk : Measurable K := by
    let f (z : b.X × ℝ) (u : ℝ) := J z.1 (z.2+u)
    have hf : Measurable (uncurry f) :=
      hj.comp ((measurable_fst.fst).prodMk (measurable_fst.snd.add measurable_snd))
    exact hf.stronglyMeasurable.integral_prod_right' |>.measurable
  have hki : Integrable K ν := by
    refine (integrable_const (b.h*b.M)).mono' hk.aestronglyMeasurable (.of_forall fun z => ?_)
    have hh := forward_bound hp (hj' z.1) (hb z.1) z.2
    rw [Real.norm_of_nonneg (show 0 ≤ K z from hh.1)]
    exact hh.2
  have hji : Integrable (uncurry J) ν :=
    (integrable_const b.M).mono' hj.aestronglyMeasurable (.of_forall fun z => by
      change ‖J z.1 z.2‖ ≤ b.M
      rw [Real.norm_of_nonneg (hb z.1 z.2).1]
      exact (hb z.1 z.2).2)
  have hu : Integrable U ν := (integrable_const _).indicator b.exception
  have hgi : Integrable (g ∘ b.π) ν := by
    rw [← b.push] at hi
    exact hi.comp_measurable b.map_measurable
  have hloc : 2/b.h * (∫ z, K z ∂ν) ≤
      A * (∫ z, g z ∂(η : Measure S)) + 2*b.M*ν.real b.bad := by
    have hpt : (fun z => 2/b.h*K z) ≤ᵐ[ν]
        (fun z => A*g (b.π z) + 2*b.M*U z) := by
      filter_upwards [b.good] with z hz
      by_cases he : z ∈ b.bad
      · rw [show U z = 1 from Set.indicator_of_mem he _,mul_one]
        refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg ha (hg _)))
        have hv : K z ≤ b.h*b.M := (forward_bound hp (hj' z.1) (hb z.1) z.2).2
        refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2/b.h)).trans_eq ?_
        field_simp
        ring
      · rw [show U z = 0 from Set.indicator_of_not_mem he _,mul_zero,add_zero]
        exact (hz he).some.bound hp (hg _) (hj' z.1) (hb z.1)
    have h := integral_mono_ae (hki.const_mul (2/b.h))
      ((hgi.const_mul A).add (hu.const_mul (2*b.M))) hpt
    rw [integral_const_mul,integral_add' (hgi.const_mul A) (hu.const_mul _),
      integral_const_mul,integral_const_mul,integral_indicator_const _ b.exception,
      smul_eq_mul,mul_one] at h
    rw [← b.push,integral_map b.map_measurable.aemeasurable hm.aestronglyMeasurable]
    exact h
  have hraw : |cost| ≤ ∫ z, uncurry J z ∂ν := by
    refine (congrArg abs b.source).trans_le ?_
    rw [← Real.norm_eq_abs]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ := ν) (uncurry b.J)
  have hw (f : b.X × ℝ → ℝ) (hf : Integrable f ν) :
      (∫ z, f z ∂ν) = ∫ x, ∫ t, b.P x t * f (x,t) ∂volume ∂b.μ := b.weighted _ hf
  rw [hw _ hji] at hraw
  rw [hw _ hki] at hloc
  refine hraw.trans ((Predictable.realave b.increments b.variance b.density_measurable
    b.density_nonneg b.joint b.primitive b.threshold b.cutoff hp b.size hM hj hb).trans ?_)
  refine (add_le_add hloc le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl b.total

end Site

open TraceOverlap

/-- Local Nᵢ(f)² at the common reference inverse, in the chosen units.
The third term is needed when the damping is not scalar. -/
def localSq (E : Set UnitTorus) (f : UnitTorusL2) (W R : UnitTorusOperator) (v : ℝ) :=
  mass E (R f) + v^4*(mass E f + mass E (W (R f)))

def cap (M σ v : ℝ) (W : UnitTorusOperator) :=
  M * (σ⁻¹)^2 + v^4*(M + M*(‖W‖*σ⁻¹)^2)

/-- The scales and damping of (damping) give the factor σ⁻² in
(extralift), uniformly over reference operators and numbers of cells. -/
theorem cap_le {M σ v : ℝ} {W : UnitTorusOperator} (hM : 0 ≤ M) (hσ : 0 < σ)
    (hs : σ ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) (hw : ‖W‖ ≤ 3) :
    cap M σ v W ≤ 11 * M * (σ⁻¹)^2 := by
  have h₀ : M ≤ M*(σ⁻¹)^2 :=
    le_mul_of_one_le_right hM (one_le_pow₀ (one_le_inv₀ hσ |>.mpr hs))
  have h₁ : M*(‖W‖*σ⁻¹)^2 ≤ M*(3*σ⁻¹)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hw (by positivity)) 2) hM
  unfold cap
  refine (add_le_add le_rfl (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ hv hv'))).trans ?_
  linarith only [h₀,h₁]

theorem local_nonneg (E : Set UnitTorus) (f : UnitTorusL2)
    (W R : UnitTorusOperator) (v : ℝ) : 0 ≤ localSq E f W R v := by
  have h (u : UnitTorusL2) : 0 ≤ mass E u := integral_nonneg (fun _ => sq_nonneg _)
  exact add_nonneg (h _) (mul_nonneg (by positivity) (add_nonneg (h _) (h _)))

theorem overlap {n : ℕ} (E : Fin n → Set UnitTorus) {f : UnitTorusL2}
    (W R : UnitTorusOperator) (v : ℝ) {M σ : ℝ} (hM : 0 ≤ M) (hf : ‖f‖ ≤ 1)
    (hR : ‖R‖ ≤ σ⁻¹) (hm : ∀ i, MeasurableSet (E i))
    (ho : ∀ x, ∑ i, (E i).indicator (fun _ => (1:ℝ)) x ≤ M) :
    ∑ i, localSq (E i) f W R v ≤ cap M σ v W := by
  have h₀ : ‖R f‖ ≤ σ⁻¹ :=
    (R.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) hf).trans hR)
  have h₁ : ‖W (R f)‖ ≤ ‖W‖*σ⁻¹ :=
    (W.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₀ (norm_nonneg _))
  have u (z : UnitTorusL2) {s : ℝ} (hz : ‖z‖ ≤ s) :
      ∑ i, mass (E i) z ≤ M*s^2 :=
    (sum_mass E z hm ho).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hz 2) hM)
  have h₂ := u f hf
  rw [one_pow,mul_one] at h₂
  unfold localSq cap
  rw [sum_add_distrib,← mul_sum,sum_add_distrib]
  exact add_le_add (u _ h₀)
    (mul_le_mul_of_nonneg_left (add_le_add h₂ (u _ h₁)) (by positivity))

/-- A single level at label t. Both spaces may vary with the level and
the interpolation parameter. Only the single-site independence between
the activation and the resampled reference is used. -/
structure Level {n : ℕ} (B : Cells.Mask n → ℝ) (t budget : ℝ) where
  S : Type
  T : Type
  [spaceS : MeasurableSpace S]
  [spaceT : MeasurableSpace T]
  η : ProbabilityMeasure S
  ξ : ProbabilityMeasure T
  D : Fin n → Set S
  refresh : Fin n → S → T
  p : ℝ
  activation : ∀ i, MeasurableSet (D i)
  measurable : ∀ i, Measurable (refresh i)
  law : ∀ i, (η : Measure S).map (refresh i) = (ξ : Measure T)
  independent : ∀ i,
    IndepFun ((D i).indicator (fun _ => (1:ℝ))) (refresh i) (η : Measure S)
  positive : 0 ≤ p
  probability : ∀ i, (η : Measure S).real (D i) ≤ p
  E : Fin n → Set UnitTorus
  M : ℝ
  nonnegative : 0 ≤ M
  regions : ∀ i, MeasurableSet (E i)
  multiplicity : ∀ x, ∑ i, (E i).indicator (fun _ => (1:ℝ)) x ≤ M
  f : UnitTorusL2
  W : UnitTorusOperator
  R : T → UnitTorusOperator
  v : ℝ
  σ : ℝ
  A : ℝ
  err : Fin n → ℝ
  norm : ‖f‖ ≤ 1
  damping : 0 < σ
  size : 0 ≤ A
  inverse : ∀ z, ‖R z‖ ≤ σ⁻¹
  weight_measurable : ∀ i, Measurable (fun z => localSq (E i) f W (R z) v)
  single : ∀ i, Nonempty (Site η (Cells.mean (Cells.difference B i) t)
    (fun s => (D i).indicator (fun _ => (1:ℝ)) s * localSq (E i) f W (R (refresh i s)) v)
    A (err i))
  total : A * (p * cap M σ v W) + ∑ i, err i ≤ budget

namespace Level
variable {n : ℕ} {B : Cells.Mask n → ℝ} {t budget : ℝ} (b : Level B t budget)

include b in
theorem slope : |Cells.slope B t| ≤ budget := by
  letI := b.spaceS
  letI := b.spaceT
  let w (i : Fin n) (z : b.T) := localSq (b.E i) b.f b.W (b.R z) b.v
  let g (i : Fin n) (s : b.S) :=
    (b.D i).indicator (fun _ => (1:ℝ)) s * w i (b.refresh i s)
  let K := cap b.M b.σ b.v b.W
  have hsum (z : b.T) : ∑ i, w i z ≤ K :=
    overlap b.E b.W (b.R z) b.v b.nonnegative b.norm (b.inverse z)
      b.regions b.multiplicity
  have hw (i : Fin n) : Measurable (w i) := b.weight_measurable i
  have hw₀ (i : Fin n) (z : b.T) : 0 ≤ w i z := local_nonneg _ _ _ _ _
  have hw₁ (i : Fin n) (z : b.T) : w i z ≤ K :=
    (single_le_sum (f := fun j => w j z) (fun j _ => hw₀ j z) (mem_univ i)).trans (hsum z)
  have hwi (i : Fin n) : Integrable (w i) (b.ξ : Measure b.T) :=
    (integrable_const K).mono' (hw i).aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_of_nonneg (hw₀ i z)]; exact hw₁ i z)
  have hcost (i : Fin n) :
      |Cells.mean (Cells.difference B i) t| ≤
        b.A * (∫ s, g i s ∂(b.η : Measure b.S)) + b.err i := by
    have hm : Measurable (g i) :=
      (measurable_const.indicator (b.activation i)).mul ((hw i).comp (b.measurable i))
    have hh (s : b.S) : g i s ∈ Set.Icc (0:ℝ) K := by
      by_cases he : s ∈ b.D i
      · simp only [g,Set.indicator_of_mem he,one_mul]
        exact ⟨hw₀ _ _,hw₁ _ _⟩
      · simp only [g,Set.indicator_of_not_mem he,zero_mul]
        exact ⟨le_rfl,(hw₀ i (b.refresh i s)).trans (hw₁ _ _)⟩
    have hi : Integrable (g i) (b.η : Measure b.S) :=
      (integrable_const K).mono' hm.aestronglyMeasurable (.of_forall fun z => by
        rw [Real.norm_of_nonneg (hh z).1]; exact (hh z).2)
    exact (b.single i).some.bound b.size hm (fun s => (hh s).1) hi
  have h := Insertion.resampled_sum (μ := (b.η : Measure b.S)) (ν := (b.ξ : Measure b.T))
    univ b.D b.refresh w (fun _ => K) b.p b.positive
    (fun i _ => b.activation i) (fun i _ => b.measurable i) (fun i _ => b.law i)
    (fun i _ => b.independent i) (fun i _ => b.probability i) (fun i _ => hw i)
    (fun i _ => hwi i) (fun i _ => hw₀ i) (integrable_const _) hsum
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at h
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hcost i)).trans ?_)
  rw [sum_add_distrib,← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left h b.size) le_rfl).trans b.total

end Level

private theorem increment {n : ℕ} (B : Cells.Mask n → ℝ) {d : ℝ}
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, Nonempty (Level B t d)) :
    |B (fun _ => true) - B (fun _ => false)| ≤ d := by
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := Cells.mean B) (f' := Cells.slope B) (a := 0) (b := 1)
    (fun t _ => (Cells.mean_derivative B t).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact (h t ⟨ht.1,ht.2.le⟩).some.slope)
    1 (Set.right_mem_Icc.mpr zero_le_one)
  rwa [Real.norm_eq_abs,Cells.zero,Cells.one,sub_zero,mul_one] at hh

end ExtraLift

/-- A finite multi-scale comparison between possibly different endpoint
laws. B i is the mean entry for each deterministic mask on level i.
The terminal stage is read at the empty mask. -/
structure ExtraLift {Ω : Type*} [MeasurableSpace Ω] (μ ν : ProbabilityMeasure Ω)
    (F G : Ω → ℝ) (τ : ℝ) where
  k : ℕ
  cells : ℕ → ℕ
  B : ∀ i, Cells.Mask (cells i) → ℝ
  d : ℕ → ℝ
  first : B 0 (fun _ => false) = ∫ ω, F ω ∂(μ : Measure Ω)
  last : B k (fun _ => false) = ∫ ω, G ω ∂(ν : Measure Ω)
  join : ∀ i < k, B i (fun _ => true) = B (i+1) (fun _ => false)
  level : ∀ i < k, ∀ t ∈ Set.Icc (0:ℝ) 1, Nonempty (ExtraLift.Level (B i) t (d i))
  budget : ∑ i ∈ range k, d i ≤ τ

theorem ExtraLift.bound {Ω : Type*} [MeasurableSpace Ω] {μ ν : ProbabilityMeasure Ω}
    {F G : Ω → ℝ} {τ : ℝ} (b : ExtraLift μ ν F G τ) :
    |(∫ ω, F ω ∂(μ : Measure Ω)) - (∫ ω, G ω ∂(ν : Measure Ω))| ≤ τ := by
  let U (i : ℕ) := b.B i (fun _ => false)
  have h (i : ℕ) (hi : i ∈ range b.k) : |U (i+1) - U i| ≤ b.d i := by
    have hi' := mem_range.mp hi
    unfold U
    rw [← b.join i hi']
    exact ExtraLift.increment (b.B i) (b.level i hi')
  rw [← b.first,← b.last,abs_sub_comm,← sum_range_sub U]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans b.budget)

end Critical.Readout
