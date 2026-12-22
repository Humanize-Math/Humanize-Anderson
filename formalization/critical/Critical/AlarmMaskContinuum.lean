import Critical.AlarmMaskPhysicalPair
import Critical.AlarmMaskExterior

/-! The tested profiles suffice for the complete comparison with a
continuum weak solution. Sparse previous masks, the exact medium,
and positivity supply the remaining hypotheses. -/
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


namespace Series
variable {x : Series v z} {a : TestingScale (windows v z)}
    {k : RareWeakPDETest} {w : ℕ → EuclideanRealL2}

theorem WeakField.tail (hw : x.WeakField d a k w) (b : x.Aligned d a)
    (hr : ∀ n, (v n).p.Origin W φ L B) :
    ∃ c : Lens, (∀ y, k.value y*c.cut y = k.value y) ∧
      Tendsto (fun j => w j-c.act (w j)) atTop (𝓝 0) := by
  obtain ⟨c,hc,he⟩ := b.exterior hr k
  let T := x.vector d a k
  have ht : Tendsto (fun p => T p - (v p.2).localizer c (T p)) rareIteratedLimit (𝓝 0) := he
  refine ⟨c,hc,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have hl := (small_radius a).mul_const (c.width+1)
  rw [zero_mul] at hl
  filter_upwards [Filter.eventually_curry_iff.mp
    (Metric.tendsto_nhds.mp ht _ (half_pos hε))] with j hj
  rw [dist_zero_right]
  let g := w j-c.act (w j)
  have hy : Tendsto (fun n => ⟪x.seen d a k (j,n)-c.act (x.seen d a k (j,n)),g⟫_ℝ)
      atTop (𝓝 (‖g‖^2)) := by
    have he : ‖g‖^2 = ⟪w j,g⟫_ℝ - ⟪w j,c.act g⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq,← c.symmetric,← inner_sub_left]
    rw [he]
    simp_rw [inner_sub_left,c.symmetric]
    exact (hw j g).sub (hw j (c.act g))
  have hz : ‖g‖^2 ≤ ε/2*‖g‖ := by
    apply le_of_tendsto hy
    filter_upwards [hj,hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn hh
    let r := windows v z n
    letI : Fact (0 < r.L) := ⟨r.lpos⟩
    rw [dist_zero_right] at hn
    have h : r.L⁻¹ = (v n).radius := inv_inv _
    have hv := c.chart_mul r.z r.L (by rw [h]; exact hh) (T (j,n))
    rw [h] at hv
    have h₀ : r.view ((v n).localizer c (T (j,n))) = c.act (x.seen d a k (j,n)) := hv
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_
      (norm_nonneg _))
    rw [← h₀,seen,← map_sub]
    exact (chart_le r.z r.L _).trans hn.le
  rcases (norm_nonneg g).eq_or_lt with hg|hg
  · exact hg.symm.trans_lt hε
  rw [sq] at hz
  exact (le_of_mul_le_mul_right hz hg).trans_lt (half_lt_self hε)

def Fields (x : Series v z) (d : ℕ) (a : TestingScale (windows v z))
    (h : EuclideanRealL2) : Prop :=
  ∀ k, ∃ w, x.WeakField d a k w ∧ Smears k h w (x.radii d) a.α

theorem Aligned.bulk (b : x.Aligned d a) (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (hg : Matrices v)
    (hl : Tendsto (length v) atTop atTop) (hα : a.α ≤ 1/4) (hf : x.Fields d a h)
    (f : EuclideanRealL2) (k : RareWeakPDETest) :
    Tendsto (x.bulk d f a false k) rareIteratedLimit (𝓝 (∫ y, h y*k.value y*(x.R d f) y)) := by
  obtain ⟨w,hw,hh⟩ := hf k
  obtain ⟨c,hc,ht⟩ := hw.tail b hr
  obtain ⟨ω,C,hω,hω',hC,hM,_⟩ := x.morrey_uniform hr hl d f
  have he := hh.moving (x.radii_pos d) (inv_nonneg.mpr (shrink_pos q).le)
    (shrink_pos q) (shrink_lt q) (x.radii_small d) b.pos.le (by linarith only [hα])
    hω (by linarith only [hω']) hC hM c hc ht
  exact tendsto_rareIteratedLimit_of_fixed_limits (b.bulk_fixed hr hj hg hα f hw) he

def Aligned.moving (b : x.Aligned d a) (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (hg : Matrices v)
    (sp : Sparse W v z) (hα : a.α ≤ 1/4) (hf : x.Fields d a h)
    (f : EuclideanRealL2) : x.Moving d f a false h where
  toMobile := b.mobile hr
  strong := b.strong hr hg hj (x.charges hr sp hj d f)
  potential := b.bulk hr hj hg sp.large hα hf f
  defect := b.loss_zero hr (weak_vanishes hf) hj hg f
  bound := b.costs hr sp hj f

end Series
end Critical.Shield.Alarm

