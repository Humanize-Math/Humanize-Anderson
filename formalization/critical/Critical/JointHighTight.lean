import Critical.JointHighLocalizer

/-! No mass is lost at infinity by the moving responses. The observation
can lie in the interior of a segment or at the last mesh point. -/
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
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}

open Metric

variable {ω : ℕ → Space Ω}

def solution (b : Look Ω m) (z : Space Ω) (f : EuclideanRealL2) :=
  b.inverse z ((radiusTime b.x)⁻¹ • (b.window z).view.adjoint f)

theorem Valid.solution_eq (h : b.Valid W φ L B J rates e K)
    (z : Space Ω) (f : EuclideanRealL2) :
    b.solution z f = (h.response z f : UnitTorusL2) := rfl

theorem Valid.localize (h : b.Valid W φ L B J rates e K)
    (z : Space Ω) {κ : ℝ} (hk : Slope (10*q.setup.δ) κ) (hπ : 2*Real.pi*Real.exp b.x ≤ 1)
    {c : Lens} {r : ℝ} (hc : c.Flat r) (hr : 0 < r)
    (hw₁ : Real.exp b.x*(c.width+1) < 1/2) (hw₂ : Real.exp b.x*(c.width+1/r) < 1/2)
    (f : EuclideanRealL2) :
    ‖b.localizer c (b.solution z f) - b.solution z (c.act f)‖ ≤
      HalfMask.price (10*q.setup.δ) κ * r * ‖f‖ := by
  let M := b.localizer c
  let R := b.inverse z
  let y := (b.window z).view.adjoint f
  let t := radiusTime b.x
  have ht := Mass.pos b.x
  have hy : ‖y‖ ≤ ‖f‖ := (b.window z).lift_norm f
  have hv : t⁻¹ • M y = M (t⁻¹ • y) := ((M.restrictScalars ℝ).map_smul t⁻¹ y).symm
  rw [solution,solution,b.lift_cut z c hw₁ f]
  change ‖M (R (t⁻¹ • y)) - R (t⁻¹ • M y)‖ ≤ _
  rw [hv]
  refine ((M*R-R*M).le_of_opNorm_le (h.comm z hk hπ hc hr hw₂) (t⁻¹ • y)).trans ?_
  have hd := mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos
  have hh := HalfMask.price_pos hd hk.1
  have hw := Real.exp_pos b.x
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy
    (inv_nonneg.mpr ht.le)) (by positivity)).trans_eq ?_
  unfold radiusTime
  field_simp
  ring

theorem localized (h : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (ω : ℕ → Space Ω) (f : EuclideanRealL2) {ε : ℝ} (he : 0 < ε) :
    ∃ c : Lens, ∀ᶠ n in atTop, Real.exp (v n).x*(c.width+1) < 1/2 ∧
      ‖(v n).solution (ω n) f - (v n).localizer c ((v n).solution (ω n) f)‖ ≤ ε := by
  let D := 10*q.setup.δ
  have hd : 0 < D := mul_pos (by norm_num) q.setup.pos
  obtain ⟨κ,hκ⟩ := Mass.slope hd
  let C := HalfMask.price D κ
  have hC : 0 ≤ C := HalfMask.price_pos hd hκ.1
  let r := ε/2/(C*‖f‖+1)
  have hp : 0 < r := by unfold r; positivity
  have ha : C*r*‖f‖ ≤ ε/2 := by
    have hh : r*(C*‖f‖+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
    linarith only [hh,hp]
  obtain ⟨c,hc,hf⟩ := Lens.approximate f hp (mul_pos q.setup.beta (half_pos he))
  have hs := radii h hN ω
  have hs₁ := hs.mul_const (c.width+1)
  have hs₂ := hs.mul_const (c.width+1/r)
  have hs₃ := hs.const_mul (2*Real.pi)
  rw [zero_mul] at hs₁ hs₂
  rw [mul_zero] at hs₃
  have hh : (0:ℝ) < 1/2 := by norm_num
  refine ⟨c,?_⟩
  filter_upwards [hs₁.eventually (gt_mem_nhds hh),hs₂.eventually (gt_mem_nhds hh),
    hs₃.eventually (gt_mem_nhds zero_lt_one)] with n h₁ h₂ hπ
  refine ⟨h₁,?_⟩
  let T := (v n).solution (ω n)
  have ht : ‖T f - T (c.act f)‖ ≤ ε/2 := by
    have he : T f - T (c.act f) = T (f - c.act f) := by
      simp only [T,solution,map_sub,smul_sub]
    rw [he,show T (f - c.act f) = _ from (h n).solution_eq (ω n) _]
    exact ((h n).bound (ω n) _).trans ((mul_le_mul_of_nonneg_left hf
      (inv_nonneg.mpr q.setup.beta.le)).trans_eq (inv_mul_cancel_left₀ q.setup.beta.ne' _))
  have hy : ‖(v n).localizer c (T f)-T (c.act f)‖ ≤ ε/2 :=
    ((h n).localize (ω n) hκ hπ.le hc hp h₁ h₂ f).trans ha
  rw [norm_sub_rev] at hy
  exact (norm_sub_le_norm_sub_add_norm_sub (T f) (T (c.act f))
    ((v n).localizer c (T f))).trans ((add_le_add ht hy).trans_eq (add_halves ε))

theorem tight (h : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (ω : ℕ → Space Ω) (f : EuclideanRealL2) {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, ∀ᶠ n in atTop, (∫ y in (closedBall 0 R)ᶜ,
      (((v n).window (ω n)).view ((v n).solution (ω n) f) y)^2) < ε^2 := by
  obtain ⟨c,hc⟩ := localized h hN ω f (half_pos he)
  refine ⟨c.width,?_⟩
  filter_upwards [hc] with n hn
  let b := (v n).window (ω n)
  letI : Fact (0 < b.L) := ⟨b.lpos⟩
  let u := (v n).solution (ω n) f
  let g := b.view u
  have hh : b.L⁻¹ = Real.exp (v n).x := by rw [show b.L = _ from length_eq _ _,inv_inv]
  have hm := c.chart_mul b.z b.L (by rw [hh]; exact hn.1) u
  rw [hh] at hm
  have h₀ : ‖g-c.act g‖ ≤ ε/2 := by
    change ‖b.view u-c.act (b.view u)‖ ≤ _
    have hv : b.view ((v n).localizer c u) = c.act (b.view u) := hm
    rw [← hv,← map_sub]
    exact (chart_le b.z b.L _).trans hn.2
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

end PointCut.Look
end Critical.Shield.Method
