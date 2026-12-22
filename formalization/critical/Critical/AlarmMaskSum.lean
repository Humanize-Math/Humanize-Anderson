import Critical.AlarmMaskPortion

/-! A sparse sum of half-mask pairings uses local L² masses
at the physical radius of the inserted layer. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


open Mass

private theorem slice_pair {w : ℝ} (b : Seed.Cover w) (S : Finset (Fin b.n))
    {u y : UnitTorusL2} {E F : ℝ} (hu : ∀ i, ‖slice b i u‖ ≤ E)
    (hy : ∀ i, ‖slice b i y‖ ≤ F) (hx : ∀ i, i ∉ S → slice b i u = 0) :
    ‖⟪y,u⟫_ℝ‖ ≤ S.card * (F*E) := by
  have he : ∑ i ∈ S, ⟪slice b i y,slice b i u⟫_ℂ = ⟪y,u⟫_ℂ := by
    rw [Finset.sum_subset (Finset.subset_univ S)
      (fun i _ hi => by rw [hx i hi,inner_zero_right])]
    simp_rw [slice_inner,← sum_inner,slice_sum]
  rw [real_pair,Real.norm_eq_abs,← he]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine (Finset.sum_le_sum (g := fun _ => F*E) fun i _ =>
    (norm_inner_le_norm _ _).trans (mul_le_mul (hy i) (hu i) (norm_nonneg _)
      ((norm_nonneg _).trans (hy i)))).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]

namespace Visit

variable (b : Visit (law P : Measure (Space Ω)) scope) (hv : Regular b.p)
    (ω : Space Ω) (i : ℕ)

theorem cut_localizer (c : Lens) (u : UnitTorusL2) (y : UnitTorus) (w : ℝ) :
    ‖HalfMask.cut y w (b.localizer c u)‖ ≤ ‖HalfMask.cut y w u‖ := by
  let S := Metric.closedBall y w
  have he (f : UnitTorusL2) : ⇑(HalfMask.cut y w f) =ᵐ[(volume : Measure UnitTorus)]
      S.indicator f := by unfold HalfMask.cut; exact MemLp.coeFn_toLp _
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [he (b.localizer c u),he u,HalfMask.point (c.onTorus b.radius b.site.z) u]
    with x h₁ h₂ h₃
  rw [h₁,h₂]
  by_cases hh : x ∈ S
  · have hh' := c.torus_range b.site.z b.radius x
    rw [Set.indicator_of_mem hh,Set.indicator_of_mem hh,localizer,h₃,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh'.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hh'.2
  · rw [Set.indicator_of_not_mem hh,Set.indicator_of_not_mem hh]

theorem local_pair (c : Lens) (u : UnitTorusL2) {E K ε : ℝ} (hE : 0 ≤ E)
    (hk : ((b.lit W hv 1 (b.prev i) ω).card:ℝ) ≤ K)
    (hh : b.radius*c.width + 2*b.cellRadius i < b.p.i.length*b.cellRadius i)
    (hu : ∀ y, ‖HalfMask.cut y (2*b.cellRadius i) u‖ ≤ E)
    (he : ‖u-b.localizer c u‖ ≤ ε) :
    let T := b.half W hv ω i
    ‖T u‖ ≤ ‖T‖*(Real.sqrt K*E+ε) ∧
    ∀ (k : UnitTorusL2) {F : ℝ}, 0 ≤ F → (∀ y, ‖HalfMask.cut y (2*b.cellRadius i) k‖ ≤ F) →
      ‖⟪T k,T u⟫_ℝ‖ ≤ ‖T‖^2 * (K*F*E + ‖k‖*ε) := by
  intro T
  let U := b.localizer c u
  let Y := b.lit W hv 1 (b.prev i) ω
  let p := b.cover i
  have hK : 0 ≤ K := (Nat.cast_nonneg _).trans hk
  have hy : ∀ j, j ∉ Y → slice p j (T U) = 0 := fun j hj =>
    b.quiet hv ω i j hj U (b.inside_localizer c u) hh
  have h₀ : ∀ j, ‖slice p j (T U)‖ ≤ ‖T‖*E :=
    fun j => (b.portion hv ω i j U).trans (mul_le_mul_of_nonneg_left
      ((b.cut_localizer c u _ _).trans (hu _)) (norm_nonneg _))
  have hr : ‖T (u-U)‖ ≤ ‖T‖*ε :=
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  have hsum : T u = T U + T (u-U) := by rw [map_sub,add_sub_cancel]
  constructor
  · have hh' := slice_pair p Y h₀ h₀ hy
    rw [real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _)] at hh'
    have h' : ‖T U‖ ≤ ‖T‖*(Real.sqrt K*E) := by
      refine le_of_sq_le_sq (hh'.trans ((mul_le_mul_of_nonneg_right hk
        (by positivity : 0 ≤ ‖T‖*E*(‖T‖*E))).trans_eq ?_)) (by positivity)
      rw [mul_pow,mul_pow,Real.sq_sqrt hK]
      ring
    rw [hsum,mul_add]
    exact (norm_add_le _ _).trans (add_le_add h' hr)
  intro k F hF hf
  have hh' := slice_pair p Y h₀ (fun j => (b.portion (W := W) hv ω i j k).trans
    (mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _))) hy
  rw [hsum,inner_add_right]
  refine (norm_add_le _ _).trans ((add_le_add (hh'.trans (mul_le_mul_of_nonneg_right hk
    (by positivity : 0 ≤ ‖T‖*F*(‖T‖*E)))) ((norm_inner_le_norm _ _).trans (mul_le_mul
      (T.le_opNorm k) hr (norm_nonneg _) (by positivity)))).trans_eq ?_)
  ring

end Visit
end Critical.Shield.Alarm

