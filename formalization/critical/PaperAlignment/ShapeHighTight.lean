import PaperAlignment.ShapeHighRegular

/-! Local freezing, tightness and convergence on sequences with
bounded insertion index. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighFreezeN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut.Look
open Set Point.High Classical

variable {b : Look Ω m} {K : ℝ} {v : ℕ → Look Ω m} {ω : ℕ → Space Ω}

theorem vary_lifted (hv : ∀ n, (v n).Valid W (χ n) L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (ω : ℕ → Space Ω) (k : RareWeakPDETest) :
    ∀ᶠ n in atTop, Inside (((v n).window (ω n)).view.adjoint k.asLp)
      (v n).u ((v n).N * Real.exp (v n).x) := by
  obtain ⟨M,hM⟩ := k.compact.isCompact.isBounded.subset_closedBall (0 : Coordinates 4)
  filter_upwards [eventually_support_subset_rareCenteredOpenCell (vary_period hv hN ω) k,
    hN.eventually (eventually_ge_atTop M)] with n hn hm
  let w := (v n).window (ω n)
  letI : Fact (0 < w.L) := ⟨w.lpos⟩
  filter_upwards [w.test_lift k hn] with y hy hh
  rw [hy,w.testC_eq k hn]
  have h₀ : k.value (w.point y) = 0 := by
    by_contra ht
    have hu := hM (subset_tsupport k.value ht)
    rw [Metric.mem_closedBall,dist_zero_right] at hu
    apply hh
    change dist y w.z ≤ (v n).N*Real.exp (v n).x
    have hh' := rareTorusDilation_dist_zero w.L (rareTorusExpansion w.L (y-w.z))
    rw [rareTorusDilation_expansion,dist_eq_norm,sub_zero,← dist_eq_norm] at hh'
    rw [hh',show w.L⁻¹ = Real.exp (v n).x by unfold w; rw [length_eq,inv_inv],mul_comm (v n).N]
    exact mul_le_mul_of_nonneg_left (hu.trans hm) (Real.exp_pos _).le
  rw [h₀,mul_zero,Complex.ofReal_zero]

end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighFrozenN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut.Look
open Set Point.High

variable {b : Look Ω m} {K : ℝ} {v : ℕ → Look Ω m} {ω : ℕ → Space Ω}
    {R : Point.High.Inverse} {h : EuclideanRealL2}


private def testing (hv : ∀ n, (v n).Valid W (χ n) L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (ω : ℕ → Space Ω) : TestingScale (fun n => (v n).window (ω n)) where
  period := vary_period hv hN ω
  α := 0
  nonnegative := le_rfl
  τ i := radiusTime (v i.2).x ^ 2
  positive i := sq_pos_of_pos (Mass.pos _)
  small := by
    have hu := ((vary_radii hv hN ω).pow 2).comp iterated_second
    rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at hu
    refine hu.congr fun i => ?_
    change radiusTime (v i.2).x = radiusTime (v i.2).x ^ 2 / radiusTime (v i.2).x
    rw [eq_div_iff (Mass.pos _).ne',sq]

private theorem test_eq {w : ℕ → Window} (d : TestingScale w) (hd : d.α = 0)
    (k : RareWeakPDETest) (i : ℕ × ℕ) :
    d.test k i = (w i.2).view.adjoint k.asLp := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext j
  rw [TestingScale.test,TestingScale.S,terminalSmoothing_repr,hd,zero_mul,zero_mul,neg_zero,
    Real.exp_zero,Complex.ofReal_one,one_mul]

theorem Frozen.vary_products (hp : Frozen v ω h R)
    (hv : ∀ n, (v n).Valid W (χ n) L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hz : ∀ᶠ n in atTop, ω n ∉ (v n).alarms) : Products v ω h R := by
  intro f
  let d := testing hv hN ω
  refine ⟨d,fun k => ((hp f k).comp iterated_second).congr' ?_⟩
  have he : ∀ᶠ n in atTop,
      (v n).frozenProduct (ω n) f.asLp k =
        (v n).product (ω n) f.asLp (((v n).window (ω n)).view.adjoint k.asLp) := by
    filter_upwards [hz,hN.eventually (eventually_ge_atTop 2),vary_lifted hv hN ω k] with n hn h₂ hk
    have hh := (hv n).unchanged h₂ hn hk
    rw [frozenProduct,product,inner_neg_right,inner_neg_right,← ((v n).a.pre (v n).index).symm,
      ← ((v n).a.pre (v n).j).symm,hh]
  filter_upwards [iterated_second.eventually he] with i hi
  rw [test_eq d rfl]
  exact hi

end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighTightN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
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


theorem vary_localized (h : ∀ n, (v n).Valid W (χ n) L B J rates e K)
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
  have hs := vary_radii h hN ω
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

theorem vary_tight (h : ∀ n, (v n).Valid W (χ n) L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (ω : ℕ → Space Ω) (f : EuclideanRealL2) {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, ∀ᶠ n in atTop, (∫ y in (closedBall 0 R)ᶜ,
      (((v n).window (ω n)).view ((v n).solution (ω n) f) y)^2) < ε^2 := by
  obtain ⟨c,hc⟩ := vary_localized h hN ω f (half_pos he)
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
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighFewN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}

variable {ω : ℕ → Space Ω} {R : Point.High.Inverse} {d : ℕ}


theorem vary_negligible_mass (h : ∀ n, (v n).Valid W (χ n) L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hj : ∀ n, (v n).j ≤ d) {c : ℕ → ℝ}
    (hc : ∀ n, |c n-1| < J*(coupling (v n).a.i.strength (v n).a.i.ε)^2/(v n).a.i.ε^2) :
    Tendsto (fun n => radiusTime (v n).x*(c n-1)) atTop (𝓝 0) := by
  let C := (1+q.setup.g)^(d+1)
  have hC : 0 < C := pow_pos (add_pos zero_lt_one q.setup.ratio) _
  have hs : Tendsto (fun n => C*|J| *(2*Real.pi)^2/(v n).N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) hs)
  let i := (v n).a.i
  have he : |c n-1| ≤ |J| *(i.strength/Real.sqrt i.length)^2/i.ε^2 :=
    (hc n).le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self J) (sq_nonneg _)) (sq_nonneg _))
  rw [norm_mul,Real.norm_of_nonneg (Mass.pos _).le,Real.norm_eq_abs]
  refine (mul_le_mul ((h n).micro_units (hj n)) he
    (abs_nonneg _) (mul_nonneg hC.le (sq_nonneg _))).trans ?_
  rw [div_pow,Real.sq_sqrt i.length_pos.le]
  have ha := i.positive
  change C*i.ε^2 * (|J| *(i.strength^2/i.length)/i.ε^2) ≤ _ / i.length
  rw [mul_assoc C, mul_div_cancel₀ _ (sq_pos_of_pos ha).ne']
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ i.coupling_pos.le (h n).record.strength 2)
      (mul_nonneg hC.le (abs_nonneg J))) i.length_pos.le)
  exact le_of_eq (by ring)

private theorem bare_graph {Z : Type} [MeasurableSpace Z] (p : Sample Z)
    (z : Z) (u : UnitTorusDomain) :
    ‖bareDomainOperator 1 u‖ ≤ 2*(‖p.A z u‖+‖p.V z‖*‖(u:UnitTorusL2)‖) := by
  have hb : bareDomainOperator 1 u = torusFreeGenerator 1 u := by simp [bareDomainOperator]
  have hc : ‖p.ref.D u‖ ≤ ‖p.A z u‖+‖p.V z‖*‖(u:UnitTorusL2)‖ := by
    refine le_trans ?_ (add_le_add le_rfl ((p.V z).le_opNorm _))
    exact (by rw [Sample.apply,add_sub_cancel_right] : ‖p.ref.D u‖ =
        ‖p.A z u - p.V z u‖).le.trans (norm_sub_le _ _)
  have he := p.ref.near u
  rw [norm_sub_rev] at he
  rw [hb]
  linarith only [he,hc,norm_sub_norm_le (torusFreeGenerator 1 u) (p.ref.D u)]

theorem Limits.vary_strong (hl : Limits v ω R) (h : ∀ n, (v n).Valid W (χ n) L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hj : ∀ n, (v n).j ≤ d) (f : EuclideanRealL2) :
    Tendsto (fun n => (v n).solution (ω n) f - ((v n).window (ω n)).view.adjoint (R f))
      atTop (𝓝 0) := by
  let A := (1+β⁻¹)*‖f‖
  let B₀ := β⁻¹*‖f‖
  refine Window.strong_of_graph (u := fun n => (h n).response (ω n) f)
    (vary_period h hN ω) (fun n => (h n).response_real _ _)
    (fun n => (h n).bound _ _) (hl.vary_response h f) (fun _ => vary_tight h hN ω f)
    (A := 2*(A+Direct.price q d * B₀)) (.of_forall fun n => ?_)
  let b := v n
  let p := b.a.pre b.j
  let u := (h n).response (ω n) f
  let t := radiusTime b.x
  have ht := Mass.pos b.x
  have hx : t*‖p.A (ω n) u‖ ≤ A := by
    refine (mul_le_mul_of_nonneg_left ((h n).source (ω n) f) ht.le).trans_eq ?_
    have he : ((v n).window (ω n)).L^2 = t⁻¹ := by rw [length_eq,inv_pow]; rfl
    rw [he,mul_inv_cancel_left₀ ht.ne']
  have hv := (h n).price (hj n) (ω n) _ (h n).level
  refine (mul_le_mul_of_nonneg_left (bare_graph p (ω n) u) ht.le).trans ?_
  rw [← mul_assoc,mul_comm _ (2:ℝ),mul_assoc,mul_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add hx
    (mul_le_mul hv ((h n).bound _ f) (norm_nonneg _) ((mul_nonneg ht.le (norm_nonneg _)).trans hv)))
    zero_le_two

end PointCut.Look
end Critical.Shield.Method
end
