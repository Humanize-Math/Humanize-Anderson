import Critical.AlarmMassInitial

/-! A local insertion is tested against the two distorted constants.
The cell projection is applied on the incoming side. This avoids
differentiating either a mask or a solution across a cell boundary. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Decay Modes Set
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {w δ κ M K R : ℝ} {a : RealAxis.HeatSymbol} {d : Kinetic}
    {p q p' q' : Medium a d (w^2) δ} {x : UnitTorus} {f : UnitTorusL2}

theorem inside_inner {v u : UnitTorusL2} (h : Inside v x R) :
    ‖⟪v,u⟫_ℂ‖ ≤ ‖v‖*ballNorm x R u := by
  let g := restrictedTorusL2 (testing R x) measurableSet_closedBall u
  have he : ⇑g =ᵐ[(volume : Measure UnitTorus)] (testing R x).indicator u :=
    by unfold g; exact MemLp.coeFn_toLp _
  have hh : ⟪v,u⟫_ℂ = ⟪v,g⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h,he] with z hz hu
    by_cases h' : z ∈ testing R x
    · rw [hu,indicator_of_mem h']
    · rw [hz h',inner_zero_left,inner_zero_left]
  exact (congrArg norm hh).trans_le (norm_inner_le_norm _ _)

def incoming (p q : Medium a d (w^2) δ) (b : Cover w) (i : Fin b.n) :=
  (p.U-q.U) (slice b i (q.state unitVector))

def impact (b : Cover w) (i : Fin b.n) (p q : Medium a d (w^2) δ) :=
  -(⟪incoming p q b i,p.state unitVector⟫_ℂ).re/w^2

theorem impact_sum (b : Cover w) (p q : Medium a d (w^2) δ) (hw : 0 < w) :
    -(⟪(p.U-q.U) (p.state unitVector),q.state unitVector⟫_ℂ).re =
      w^2 * ∑ i, impact b i p q := by
  simp only [impact,incoming,← Finset.sum_div,mul_div_cancel₀ _ (sq_pos_of_pos hw).ne',
    Finset.sum_neg_distrib,← Complex.re_sum,← sum_inner,← map_sum,slice_sum]
  rw [← Complex.conj_re ⟪(p.U-q.U) (p.state unitVector),q.state unitVector⟫_ℂ,
    inner_conj_symm,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
    inner_sub_right,inner_sub_left,p.symm,q.symm]

structure Impact (b : Cover w) (i : Fin b.n) (p q : Medium a d (w^2) δ) (M K : ℝ) :
    Prop where
  lower : 0 < w
  fee : 0 ≤ M
  size : 0 ≤ K
  norm : ‖p.U-q.U‖ ≤ M/w^2
  acts : ∀ u, Inside u (b.center i) w → Inside ((p.U-q.U) u) (b.center i) (2*w)
  pre : ‖slice b i (q.state unitVector)‖ ≤ w^2*K
  post : ballNorm (b.center i) (2*w) (p.state unitVector) ≤ w^2*K

namespace Impact
variable {b : Cover w} {i : Fin b.n} (h : Impact b i p q M K)
include h

theorem size_in : ‖incoming p q b i‖ ≤ M*K := by
  have hw := h.lower
  have hm := h.fee
  exact (((p.U-q.U).le_opNorm _).trans (mul_le_mul h.norm h.pre (norm_nonneg _)
    (by positivity))).trans_eq (by field_simp; ring)

theorem bound : |impact b i p q| ≤ M*K^2 := by
  have hm := h.fee
  have hk := h.size
  rw [impact,abs_div,abs_neg,abs_of_pos (sq_pos_of_pos h.lower),
    div_le_iff₀ (sq_pos_of_pos h.lower)]
  exact (Complex.abs_re_le_norm _).trans (((inside_inner (h.acts _ (slice_inside b i _))).trans
    (mul_le_mul h.size_in h.post (norm_nonneg _) (by positivity))).trans_eq (by ring))

omit h in
theorem vanish (he : ∀ u, Inside u (b.center i) w → p.U u = q.U u) :
    impact b i p q = 0 := by
  rw [impact,incoming,ContinuousLinearMap.sub_apply,he _ (slice_inside b i _),sub_self,
    inner_zero_left,Complex.zero_re,neg_zero,zero_div]

theorem compare (h' : Impact b i p' q' M K) {E : ℝ} (he : 0 ≤ E)
    (ha : ∀ u, Inside u (b.center i) w → (p.U-q.U) u = (p'.U-q'.U) u)
    (hu : ‖slice b i (q.state unitVector-q'.state unitVector)‖ ≤ w^2*E)
    (hv : ballNorm (b.center i) (2*w) (p.state unitVector-p'.state unitVector) ≤ w^2*E) :
    |impact b i p q-impact b i p' q'| ≤ 2*M*K*E := by
  have hw := h.lower
  have hm := h.fee
  have hk := h.size
  let f := slice b i (q.state unitVector-q'.state unitVector)
  have heq : incoming p q b i - incoming p' q' b i = (p.U-q.U) f := by
    unfold incoming f
    rw [slice_sub,map_sub,ha _ (slice_inside b i (q'.state unitVector))]
  have hh : ‖(p.U-q.U) f‖ ≤ M*E :=
    (((p.U-q.U).le_opNorm _).trans (mul_le_mul h.norm hu (norm_nonneg _)
      (by positivity))).trans_eq (by field_simp; ring)
  have h₁ : ‖⟪(p.U-q.U) f,p'.state unitVector⟫_ℂ‖ ≤ M*E*(w^2*K) :=
    (inside_inner (h.acts _ (slice_inside b i _))).trans
      (mul_le_mul hh h'.post (norm_nonneg _) (by positivity))
  have h₂ : ‖⟪incoming p q b i,p.state unitVector-p'.state unitVector⟫_ℂ‖ ≤ M*K*(w^2*E) :=
    (inside_inner (h.acts _ (slice_inside b i _))).trans
      (mul_le_mul h.size_in hv (norm_nonneg _) (by positivity))
  rw [impact,impact,← sub_div,show -(⟪incoming p q b i,p.state unitVector⟫_ℂ).re - -(⟪incoming p' q' b i,p'.state unitVector⟫_ℂ).re = -((⟪incoming p q b i,p.state unitVector⟫_ℂ).re-(⟪incoming p' q' b i,p'.state unitVector⟫_ℂ).re) by ring,abs_div,abs_neg,abs_of_pos (sq_pos_of_pos hw),
    div_le_iff₀ (sq_pos_of_pos hw),← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [show ⟪incoming p q b i,p.state unitVector⟫_ℂ -
      ⟪incoming p' q' b i,p'.state unitVector⟫_ℂ =
      ⟪(p.U-q.U) f,p'.state unitVector⟫_ℂ +
        ⟪incoming p q b i,p.state unitVector-p'.state unitVector⟫_ℂ by
    rw [← heq,inner_sub_right,inner_sub_left]
    abel]
  exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

end Impact
end Critical.Shield.Alarm.Mass
