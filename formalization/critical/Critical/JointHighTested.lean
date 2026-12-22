import Critical.JointHighExterior

/-! Identification of the moving product from continuum estimates
on the same sequence of tested fields. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


namespace Journey
variable (a : Journey v W φ L B J rates e K)
    (ω : ℕ → Space Ω) {R : Point.High.Inverse} {h : EuclideanRealL2}

theorem tail (k : RareWeakPDETest) {w : ℕ → EuclideanRealL2} (hw : a.WeakField ω k w) :
    ∃ c : Lens, (∀ y, k.value y*c.cut y = k.value y) ∧
      Tendsto (fun j => w j-c.act (w j)) atTop (𝓝 0) := by
  obtain ⟨c,hc,he⟩ := a.exterior ω k
  let T := a.vector ω k
  have ht : Tendsto (fun p => T p - (v p.2).localizer c (T p)) rareIteratedLimit (𝓝 0) := he
  refine ⟨c,hc,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have hl := (Look.radii a.valid a.large ω).mul_const (c.width+1)
  rw [zero_mul] at hl
  filter_upwards [Filter.eventually_curry_iff.mp
    (Metric.tendsto_nhds.mp ht _ (half_pos hε))] with j hj
  rw [dist_zero_right]
  let g := w j-c.act (w j)
  have hy : Tendsto (fun n => ⟪a.seen ω k (j,n)-c.act (a.seen ω k (j,n)),g⟫_ℝ)
      atTop (𝓝 (‖g‖^2)) := by
    have he : ‖g‖^2 = ⟪w j,g⟫_ℝ - ⟪w j,c.act g⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq,← c.symmetric,← inner_sub_left]
    rw [he]
    simp_rw [inner_sub_left,c.symmetric]
    exact (hw j g).sub (hw j (c.act g))
  have hz : ‖g‖^2 ≤ ε/2*‖g‖ := by
    apply le_of_tendsto hy
    filter_upwards [hj,hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn hh
    let r := (v n).window (ω n)
    letI : Fact (0 < r.L) := ⟨r.lpos⟩
    rw [dist_zero_right] at hn
    have h : r.L⁻¹ = Real.exp (v n).x := by rw [show r.L = _ from length_eq _ _,inv_inv]
    have hv := c.chart_mul r.z r.L (by rw [h]; exact hh) (T (j,n))
    rw [h] at hv
    have h₀ : r.view ((v n).localizer c (T (j,n))) = c.act (a.seen ω k (j,n)) := hv
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_
      (norm_nonneg _))
    rw [← h₀,seen,← map_sub]
    exact (chart_le r.z r.L _).trans hn.le
  rcases (norm_nonneg g).eq_or_lt with hg|hg
  · exact hg.symm.trans_lt hε
  rw [sq] at hz
  exact (le_of_mul_le_mul_right hz hg).trans_lt (half_lt_self hε)



theorem bulk_limit (hl : Limits v ω R) (hf : a.Fields ω h)
    (f : EuclideanRealL2) (k : RareWeakPDETest) :
    Tendsto (a.bulk ω k f) rareIteratedLimit (𝓝 (∫ y, h y*k.value y*(R f) y)) := by
  obtain ⟨w,hw,hh⟩ := hf k
  obtain ⟨c,hc,ht⟩ := a.tail ω k hw
  obtain ⟨r,C,hr,hr',hC,hM⟩ := hl.morrey a.valid a.large f
  have he := hh.moving a.radii_pos zero_le_one
    (shrink_pos q) (shrink_lt q) a.radii_small (by norm_num) (by norm_num)
    hr hr' hC (fun y _ => hM y) c hc ht
  exact tendsto_rareIteratedLimit_of_fixed_limits (a.bulk_fixed ω hl k f hw) he

theorem products (hl : Limits v ω R) (hf : a.Fields ω h)
    (hz : ∀ᶠ n in atTop, ω n ∉ (v n).alarms) : Products v ω h R := by
  intro f
  refine ⟨a.testing ω,fun k => ?_⟩
  have hh := ((a.bulk_limit ω hl hf f.asLp k).add
    (a.loss_zero ω hl (a.weak_vanishes ω hf) k f.asLp)).sub (a.moved_zero ω hz k f.asLp)
  rw [add_zero,sub_zero] at hh
  exact hh.congr fun p => (a.split ω k f.asLp p).symm

end Journey
end PointCut.Look
end Critical.Shield.Method
