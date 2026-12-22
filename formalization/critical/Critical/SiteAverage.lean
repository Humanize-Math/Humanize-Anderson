import Critical.Predictable
import Critical.Nuclear

/-! §§5–6. On the displaced line the full difference factors through
one insertion. The finite rank approximation is made to the insertion
itself. Bad anchors pay the crude bound, with no derivative of a mask. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory ProbabilityTheory RealAverage Function
open scoped NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

/-- All estimates refer to the same displacement of the same single
insertion. K approximates the insertion V, before multiplication by
the two resolvents. -/
structure RankCost (J : ℝ) (r c ε : ℝ) where
  A : UnitTorusOperator
  B : UnitTorusOperator
  V : UnitTorusOperator
  K : UnitTorusOperator
  S : Submodule ℂ UnitTorusL2
  [finite : FiniteDimensional ℂ S]
  range : ∀ f, K f ∈ S
  error : Nuclear (V-K)
  rank : (Module.finrank ℂ S:ℝ) ≤ r
  cost : J = nuc (A*V*B)
  op : ‖A*V*B‖ ≤ c
  remainder : (r+1)*(‖A‖*nuc (V-K)*‖B‖) ≤ ε

theorem RankCost.bound {J r c ε : ℝ} (p : RankCost J r c ε) : J ≤ r*c+ε := by
  letI := p.finite
  have hr := p.rank
  have ht := p.op
  have hu := p.error.nonneg
  have hv := nuc_sandwich_rank_le p.S p.range p.error p.A p.B
  rw [p.cost]
  refine hv.trans (add_le_add (mul_le_mul hr ht (norm_nonneg _)
      ((Nat.cast_nonneg _).trans hr)) ?_)
  exact (mul_le_mul_of_nonneg_right (add_le_add hr le_rfl) (by positivity)).trans p.remainder

/-- At a good anchor the collar and local inverse estimates are needed
only for the displacement average of an operator norm majorant. -/
structure Anchor (J : ℝ → ℝ) (t h G : ℝ) where
  r : ℝ
  c : ℝ → ℝ
  ε : ℝ
  small : IntegrableOn c (Set.Ioc 0 h)
  rank : ∀ᵐ u ∂(volume.restrict (Set.Ioc 0 h)), Nonempty (RankCost (J (t+u)) r (c u) ε)
  localAverage : 2/h * (r * (∫ u in Set.Ioc 0 h, c u) + h*ε) ≤ G

theorem Anchor.bound {J : ℝ → ℝ} {t h G M : ℝ} (p : Anchor J t h G)
    (hh : 0 < h) (hm : Measurable J) (hb : ∀ t, J t ∈ Set.Icc (0:ℝ) M) :
    2/h * forward h J t ≤ G := by
  have hi : IntegrableOn (fun u : ℝ => J (t+u)) (Set.Ioc 0 h) :=
    (integrable_const M).mono' (hm.comp (measurable_const.add measurable_id)).aestronglyMeasurable
      (.of_forall fun u => by rw [Real.norm_of_nonneg (hb _).1]; exact (hb _).2)
  apply le_trans _ p.localAverage
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc := p.small.const_mul p.r
  have he := integral_mono_ae hi (hc.add (integrable_const p.ε))
    (p.rank.mono fun _ hr => hr.some.bound)
  rw [integral_add' hc (integrable_const _),integral_const_mul,
    setIntegral_const,Real.volume_real_Ioc_of_le hh.le,sub_zero,smul_eq_mul] at he
  exact he

/-- A real coordinate disintegration of the test expectation and the
unweighted refreshed majorant. The score increments live under the
actual joint law with density P. Only the accumulated conditional
variance is bounded deterministically. The exceptional set can depend
on all coordinates, including the anchor. -/
structure SiteAverage (cost gain err : ℝ) where
  X : Type
  [space : MeasurableSpace X]
  μ : Measure X
  finite : SFinite μ
  P : X → ℝ → ℝ
  ν : Measure (X × ℝ)
  probability : IsProbabilityMeasure ν
  joint : ν = (μ.prod volume).withDensity (fun z => ENNReal.ofReal (P z.1 z.2))
  density_measurable : Measurable (uncurry P)
  density_nonneg : ∀ x t, 0 ≤ P x t
  n : ℕ
  filtration : Filtration ℕ (inferInstance : MeasurableSpace (X × ℝ))
  Y : ℕ → X × ℝ → ℝ
  U : ℕ → X × ℝ → ℝ≥0
  B : ℝ≥0
  increments : Predictable.Increments ν n filtration Y U
  variance : ∀ᵐ z ∂ν, Predictable.variance U n z ≤ (B:ℝ)
  primitive : ∀ᵐ x ∂μ, ∀ a b, a ≤ b →
    P x b - P x a = ∫ t in Set.Ioc a b, P x t * Predictable.total Y n (x,t)
  J : X → ℝ → ℝ
  G : X → ℝ → ℝ
  bad : Set (X × ℝ)
  M : ℝ
  h : ℝ
  A : ℝ
  L : ℝ
  ρ : ℝ
  positive : 0 < h
  nonnegative : 0 ≤ M
  size : h*A ≤ 1
  cutoff : 0 ≤ A
  threshold : 2*(B:ℝ)+L+1 ≤ A
  measurable : Measurable (uncurry J)
  crude : ∀ x t, J x t ∈ Set.Icc (0:ℝ) M
  integrable : Integrable (fun z : X × ℝ => P z.1 z.2 * G z.1 z.2) (μ.prod volume)
  sign : ∀ x t, 0 ≤ G x t
  source : cost = ∫ x, ∫ t, P x t * J x t ∂volume ∂μ
  reference : gain = ∫ x, ∫ t, P x t * G x t ∂volume ∂μ
  exception : MeasurableSet bad
  rare : (∫ x, ∫ t, bad.indicator (uncurry P) (x,t) ∂volume ∂μ) ≤ ρ
  good : ∀ x t, (x,t) ∉ bad → Nonempty (Anchor (J x) t h (G x t))
  total : 2*M*ρ + h*M*Real.exp (-L) ≤ err

namespace SiteAverage
variable {cost gain err : ℝ} (b : SiteAverage cost gain err)
include b

theorem bound : cost ≤ gain + err := by
  letI := b.space
  letI := b.finite
  letI := b.probability
  have prob : Integrable (uncurry b.P) (b.μ.prod volume) := by
    have hi : Integrable (fun _ => (1:ℝ)) b.ν := integrable_const _
    have hm := b.density_measurable.ennreal_ofReal
    rw [b.joint] at hi
    change Integrable (fun _ => (1:ℝ))
      ((b.μ.prod volume).withDensity (fun z => ENNReal.ofReal (uncurry b.P z))) at hi
    rw [integrable_withDensity_iff_integrable_smul' hm
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
    have hn (z : b.X × ℝ) : 0 ≤ uncurry b.P z := b.density_nonneg z.1 z.2
    simpa only [ENNReal.toReal_ofReal (hn _),smul_eq_mul,mul_one] using hi
  let U := b.bad.indicator (uncurry b.P)
  let F (z : b.X × ℝ) := forward b.h (b.J z.1) z.2
  let V (z : b.X × ℝ) := b.P z.1 z.2 * b.G z.1 z.2
  have hp := b.positive
  have hm (x : b.X) : Measurable (b.J x) :=
    b.measurable.comp ((measurable_const (a := x)).prodMk measurable_id)
  have hmf : Measurable F := by
    let g (z : b.X × ℝ) (u : ℝ) := b.J z.1 (z.2+u)
    have hg : Measurable (uncurry g) :=
      b.measurable.comp ((measurable_fst.fst).prodMk (measurable_fst.snd.add measurable_snd))
    exact hg.stronglyMeasurable.integral_prod_right' |>.measurable
  have hi : Integrable (fun z : b.X × ℝ => b.P z.1 z.2 * F z) (b.μ.prod volume) := by
    refine (prob.norm.mul_const (b.h*b.M)).mono' (prob.aestronglyMeasurable.mul
      hmf.aestronglyMeasurable) (.of_forall fun z => ?_)
    have hv := forward_bound hp (hm z.1) (b.crude z.1) z.2
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ F z from hv.1)]
    exact mul_le_mul_of_nonneg_left hv.2 (norm_nonneg _)
  have hu : Integrable U (b.μ.prod volume) := prob.indicator b.exception
  have hv : Integrable V (b.μ.prod volume) := b.integrable
  have hx : 2/b.h * (∫ x, ∫ t, b.P x t * F (x,t) ∂volume ∂b.μ) ≤
      gain + 2*b.M*b.ρ := by
    refine le_trans ?_ (add_le_add b.reference.ge (le_refl _))
    rw [← integral_const_mul]
    refine le_trans (integral_mono_ae (hi.integral_prod_left.const_mul (2/b.h))
      (hv.integral_prod_left.add (hu.integral_prod_left.const_mul (2*b.M))) ?_) ?_
    · filter_upwards [hi.prod_right_ae,hv.prod_right_ae,hu.prod_right_ae] with x hx hy hz
      rw [← integral_const_mul,Pi.add_apply,← integral_const_mul,← integral_add hy (hz.const_mul _)]
      refine integral_mono (hx.const_mul _) (hy.add (hz.const_mul _)) fun t => ?_
      change 2/b.h * (b.P x t * F (x,t)) ≤ b.P x t * b.G x t + 2*b.M*U (x,t)
      have hn := b.density_nonneg x t
      by_cases he : (x,t) ∈ b.bad
      · rw [show U (x,t) = b.P x t from Set.indicator_of_mem he _]
        refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hn (b.sign x t)))
        have hle : F (x,t) ≤ b.h*b.M := (forward_bound hp (hm x) (b.crude x) t).2
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hn)
          (by positivity : 0 ≤ 2/b.h)).trans_eq ?_
        field_simp
        ring
      · rw [show U (x,t) = 0 from Set.indicator_of_not_mem he _,mul_zero,add_zero,mul_left_comm]
        exact mul_le_mul_of_nonneg_left ((b.good x t he).some.bound hp (hm x) (b.crude x)) hn
    · rw [integral_add' hv.integral_prod_left (hu.integral_prod_left.const_mul _),integral_const_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left b.rare (mul_nonneg (by norm_num) b.nonnegative))
  rw [b.source]
  refine (Predictable.realave b.increments b.variance b.density_measurable b.density_nonneg
    b.joint b.primitive b.threshold b.cutoff hp b.size b.nonnegative b.measurable b.crude).trans ?_
  refine (add_le_add hx le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl b.total

end SiteAverage
end Critical
