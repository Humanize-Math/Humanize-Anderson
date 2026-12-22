import Critical.AlarmMaskTails

/-! No mass escapes to infinity in the expanding charts. The same
compact cutoff works at every preceding stage for a given input. -/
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

open Metric

namespace Series
variable (x : Series v z)

theorem localize (hr : ∀ n, (v n).p.Origin W φ L B)
    (hs : Tendsto (fun n => (v n).radius) atTop (𝓝 0)) (f : EuclideanRealL2)
    {ε : ℝ} (he : 0 < ε) :
    ∃ c : Lens, ∀ᶠ n in atTop, (v n).radius*(c.width+1) < 1/2 ∧
      ∀ d : ℕ, ‖((x.track n).u d f:UnitTorusL2) -
        (v n).localizer c ((x.track n).u d f)‖ ≤ ε := by
  let D := 10*q.setup.δ
  have hd : 0 < D := mul_pos (by norm_num) q.setup.pos
  obtain ⟨κ,hκ⟩ := Mass.slope hd
  let K := HalfMask.price D κ
  have hK : 0 ≤ K := HalfMask.price_pos hd hκ.1
  let r := ε/2/(K*‖f‖+1)
  have hp : 0 < r := by unfold r; positivity
  have ha : K*r*‖f‖ ≤ ε/2 := by
    have hh : r*(K*‖f‖+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
    linarith only [hh,hp]
  obtain ⟨c,hc,hf⟩ := Lens.approximate f hp (mul_pos hd (half_pos he))
  have hs₁ := hs.mul_const (c.width+1)
  have hs₂ := hs.mul_const (c.width+1/r)
  have hs₃ := hs.const_mul (2*Real.pi)
  rw [zero_mul] at hs₁ hs₂
  rw [mul_zero] at hs₃
  have hh : (0:ℝ) < 1/2 := by norm_num
  refine ⟨c,?_⟩
  filter_upwards [hs₁.eventually (gt_mem_nhds hh),hs₂.eventually (gt_mem_nhds hh),
    hs.eventually (gt_mem_nhds zero_lt_one),hs₃.eventually (gt_mem_nhds zero_lt_one)]
    with n h₁ h₂ hu hπ
  refine ⟨h₁,fun j => ?_⟩
  let T := ((x.track n).level j).output
  have ht : ‖T f - T (c.act f)‖ ≤ ε/2 := by
    rw [← map_sub]
    refine (T.le_of_opNorm_le (((x.track n).level j).output_bound hd ((x.track n).prior j)) _).trans ?_
    exact ((mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr hd.le)).trans_eq (inv_mul_cancel_left₀ hd.ne' _))
  have hy : ‖(v n).localizer c (T f)-T (c.act f)‖ ≤ ε/2 :=
    ((x.track n).normalized_comm (hr n) hκ hu.le hπ.le j hc hp h₁ h₂ f).trans ha
  rw [norm_sub_rev] at hy
  exact (norm_sub_le_norm_sub_add_norm_sub (T f) (T (c.act f))
    ((v n).localizer c (T f))).trans ((add_le_add ht hy).trans_eq (add_halves ε))

theorem tight (hr : ∀ n, (v n).p.Origin W φ L B)
    (hs : Tendsto (fun n => (v n).radius) atTop (𝓝 0)) (f : EuclideanRealL2)
    (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, ∀ᶠ n in atTop, (∫ y in (closedBall 0 R)ᶜ,
      ((windows v z n).view ((x.track n).u d f) y)^2) < ε^2 := by
  obtain ⟨c,hc⟩ := x.localize hr hs f (half_pos he)
  refine ⟨c.width,?_⟩
  filter_upwards [hc] with n hn
  let b := windows v z n
  letI : Fact (0 < b.L) := ⟨b.lpos⟩
  let u := ((x.track n).u d f:UnitTorusL2)
  let g := b.view u
  have hh : b.L⁻¹ = (v n).radius := inv_inv _
  have hm := c.chart_mul b.z b.L (by rw [hh]; exact hn.1) u
  rw [hh] at hm
  have h₀ : ‖g-c.act g‖ ≤ ε/2 := by
    change ‖b.view u-c.act (b.view u)‖ ≤ _
    have hv : b.view ((v n).localizer c u) = c.act (b.view u) := hm
    rw [← hv,← map_sub]
    exact (chart_le b.z b.L _).trans (hn.2 _)
  have hi := (Lp.memLp (g-c.act g)).integrable_sq
  have ht : (∫ y in (closedBall 0 c.width)ᶜ, (g y)^2) ≤ ∫ y, ((g-c.act g) y)^2 := by
    rw [← integral_indicator isClosed_closedBall.measurableSet.compl]
    refine integral_mono_of_nonneg (.of_forall fun _ =>
      Set.indicator_nonneg (fun _ _ => sq_nonneg _) _) hi ?_
    filter_upwards [c.action g,Lp.coeFn_sub g (c.act g)] with y hy hz
    by_cases hw : y ∈ (closedBall 0 c.width)ᶜ
    · have h : c.cut y = 0 := by
        by_contra h'
        exact hw (by rw [mem_closedBall,dist_zero_right]; exact c.extent h')
      rw [Set.indicator_of_mem hw,hz,Pi.sub_apply,hy,h,zero_mul,sub_zero]
    · rw [Set.indicator_of_not_mem hw]
      exact sq_nonneg _
  have heq : (∫ y, ((g-c.act g) y)^2) = ‖g-c.act g‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [RCLike.inner_apply',RCLike.conj_to_real,sq]
  exact ht.trans_lt (heq.trans_lt (pow_lt_pow_left₀ (h₀.trans_lt (half_lt_self he))
    (norm_nonneg _) (by norm_num)))

end Series
end Critical.Shield.Alarm
