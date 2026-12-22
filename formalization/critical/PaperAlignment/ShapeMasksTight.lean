import PaperAlignment.ShapeMasksLocal

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMaskAligned : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Series
variable {x : Series v z} {a : TestingScale (windows v z)}

namespace Aligned
variable (b : x.Aligned d a) (hr : ∀ n, (v n).p.Origin W (χ n) L B)

include b hr

theorem vary_size : ∀ᶠ p in rareIteratedLimit, ‖x.distorted d a false p‖ ≤
    Medium.ceiling a.α (10*q.setup.δ) := by
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hc := Medium.ceiling_nonneg b.pos hd
  filter_upwards [iterated_second.eventually (a.vanishing.eventually
    (gt_mem_nhds zero_lt_one))] with p hp
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro f
  let y := (x.track p.2).medium (d+p.1)
  obtain ⟨G,hG,hk,_⟩ := (hr p.2).reference ((v p.2).j-(d+p.1))
  have hs : ((x.track p.2).level (d+p.1)).s ≤ 1 :=
    ((x.track p.2).prior _).trans hp.le
  rw [b.apply]
  exact (y.test_uniform hG (hk.trans (matrixKinetic_eq_heat hG)) hd b.pos hs _).trans
    (mul_le_mul_of_nonneg_left ((windows v z p.2).lift_norm f) hc)

theorem vary_approx (f : EuclideanRealL2) :
    Tendsto (fun p => x.distorted d a false p f - x.inverseLift d p f)
      rareIteratedLimit (𝓝 0) := by
  let D := 10*q.setup.δ
  have hd : 0 < D := mul_pos (by norm_num) q.setup.pos
  refine beam_dense (Medium.ceiling_nonneg b.pos hd) (inv_nonneg.mpr hd.le) (b.vary_size hr)
    (x.inverseLift_bound d) (fun k => ?_) f
  have ht := (a.small.mul_const (TestingScale.energy k)).const_mul ((4+a.α)/D)
  rw [zero_mul,mul_zero] at ht
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (.of_forall fun _ => norm_nonneg _) ((iterated_second.eventually (a.ready k)).mono
      fun p hp => ?_) ht)
  obtain ⟨u,hu,_,_,hb⟩ := hp
  let y := (x.track p.2).medium (d+p.1)
  obtain ⟨G,hG,hk,_⟩ := (hr p.2).reference ((v p.2).j-(d+p.1))
  have hh := y.test_approx hG (hk.trans (matrixKinetic_eq_heat hG)) hd b.pos.le u
  rw [hu] at hh
  rw [b.apply]
  have ha := b.pos
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [b.time p]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb
    (div_nonneg y.step.pos.le (windows v z p.2).pos.le))
  rw [← mul_assoc,div_mul_cancel₀ _ (windows v z p.2).pos.ne']

end Aligned
end Series
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMaskMobile : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Series
variable {x : Series v z} {a : TestingScale (windows v z)}

private theorem vary_close_cut {A B : ℕ × ℕ → Beam}
    (h : ∀ f, Tendsto (fun p => A p f - B p f) rareIteratedLimit (𝓝 0))
    (c : Lens) (f : EuclideanRealL2)
    (ht : Tendsto (fun p => B p (c.act f) - (v p.2).localizer c (B p f))
      rareIteratedLimit (𝓝 0)) :
    Tendsto (fun p => A p (c.act f) - (v p.2).localizer c (A p f))
      rareIteratedLimit (𝓝 0) := by
  have he : Tendsto (fun p => (v p.2).localizer c (A p f-B p f))
      rareIteratedLimit (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (.of_forall fun _ => norm_nonneg _) (.of_forall fun p => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp (h f)))
    exact HalfMask.contract _ (c.torus_range _ _) _
  have hx := ((h (c.act f)).add ht).sub he
  rw [zero_add,sub_zero] at hx
  exact hx.congr fun i => by rw [map_sub]; abel

theorem Aligned.vary_cut (b : x.Aligned d a) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (c : Lens) (f : EuclideanRealL2) :
    Tendsto (fun p => x.inverseLift d p (c.act f) -
      (v p.2).localizer c (x.inverseLift d p f)) rareIteratedLimit (𝓝 0) := by
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  obtain ⟨κ,hκ⟩ := Mass.slope hd
  let C := HalfMask.price (10*q.setup.δ) κ
  have hC : 0 ≤ C := HalfMask.price_pos hd hκ.1
  have ht := (a.small.sqrt.const_mul (C*c.slope)).mul_const ‖f‖
  rw [Real.sqrt_zero,mul_zero,zero_mul] at ht
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (.of_forall fun _ => norm_nonneg _) ?_ ht)
  filter_upwards [ready_radius a c] with p hp
  let r := (x.track p.2).medium (d+p.1)
  let s := ((x.track p.2).level (d+p.1)).s
  let t := (v p.2).radius
  let M := (v p.2).localizer c
  let u := (windows v z p.2).view.adjoint f
  have hs : 0 < s := r.step.pos
  have ht : 0 < t := (v p.2).radius_pos
  have hf : ‖u‖ ≤ ‖f‖ := (windows v z p.2).lift_norm f
  have hl : (windows v z p.2).view.adjoint (c.act f) = M u :=
    (v p.2).lift_cut _ _ hp.1 f
  have hm : ‖M*r.step.R - r.step.R*M‖ ≤ C*(c.slope/t)*Real.sqrt s^3 :=
    (x.track p.2).inverse_comm (hr p.2) hκ hp.2.1 hp.2.2 (d+p.1) c
  change ‖r.step.R ((s⁻¹:ℝ) • (windows v z p.2).view.adjoint (c.act f)) -
    M (r.step.R ((s⁻¹:ℝ) • u))‖ ≤ _
  have hv : s⁻¹ • M u = M (s⁻¹ • u) := ((M.restrictScalars ℝ).map_smul s⁻¹ u).symm
  rw [hl,hv,norm_sub_rev]
  have hc := c.slope_pos
  refine ((M*r.step.R-r.step.R*M).le_of_opNorm_le hm (s⁻¹ • u)).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),b.time p,Real.sqrt_div hs.le]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr hs.le)) (by positivity)).trans_eq ?_
  change C*(c.slope/t)*Real.sqrt s^3*(s⁻¹*‖f‖) = C*c.slope*(Real.sqrt s/t)*‖f‖
  rw [pow_succ,Real.sq_sqrt hs.le]
  field_simp
  ring

def Aligned.vary_mobile (b : x.Aligned d a) (hr : ∀ n, (v n).p.Origin W (χ n) L B) :
    x.Mobile d a false where
  K := Medium.ceiling a.α (10*q.setup.δ)
  nonneg := Medium.ceiling_nonneg b.pos (mul_pos (by norm_num) q.setup.pos)
  size := b.vary_size hr
  cuts c f := vary_close_cut (b.vary_approx hr) c f (b.vary_cut hr c f)

end Series
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMaskTight : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

open Metric

namespace Series
variable (x : Series v z)

theorem vary_localize (hr : ∀ n, (v n).p.Origin W (χ n) L B)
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

theorem vary_tight (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hs : Tendsto (fun n => (v n).radius) atTop (𝓝 0)) (f : EuclideanRealL2)
    (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, ∀ᶠ n in atTop, (∫ y in (closedBall 0 R)ᶜ,
      ((windows v z n).view ((x.track n).u d f) y)^2) < ε^2 := by
  obtain ⟨c,hc⟩ := x.vary_localize hr hs f (half_pos he)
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
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMaskMass : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


open Metric

theorem Series.vary_small_mass (x : Series v z) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hl : Tendsto (length v) atTop atTop) (d : ℕ) (f : EuclideanRealL2) :
    ∃ r : ℕ → ℝ, Summable r ∧ (∀ i, 0 < r i) ∧ ∀ i : ℕ, ∀ᶠ n in atTop,
      d+i < (v n).j → ∀ y : UnitTorus, ‖HalfMask.cut y (2*(v n).cellRadius (d+i))
        ((x.track n).u d f)‖ ≤ r i := by
  obtain ⟨s,M,θ,hs,hM,hθ,ht,he⟩ := x.vary_dyadic_mass hr hl d f
  obtain ⟨C,p,hC,hp,h⟩ := HalfMask.dyadic (fun n => (v n).radius_pos) hs hM hθ ht
    (x.bound d f) (by
      intro j
      filter_upwards [he j] with n hn
      simpa only [Window.L,div_eq_mul_inv,inv_inv] using hn)
  let a := shrink q
  let b := Real.sqrt (a^p)
  let K := Real.sqrt ((C+1)*(2:ℝ)^p)
  have ha : 0 < a := shrink_pos q
  have hb : 0 < b := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ha _)
  have hk : 0 < K := by unfold K; positivity
  have hb' : b < 1 := by
    have h₁ : b^2 = a^p := Real.sq_sqrt (by positivity)
    have h₂ : a^p < 1 := Real.rpow_lt_one ha.le (shrink_lt _) hp
    nlinarith only [h₁,h₂]
  refine ⟨fun i => K*b^i,(summable_geometric_of_lt_one hb.le hb').mul_left _,
    fun _ => by positivity,fun i => ?_⟩
  filter_upwards [h (2*a^i) (by positivity)] with n hn hi y
  have hw := (v n).cellRadius_pos (d+i)
  have hu : 2*(v n).cellRadius (d+i) ≤ (v n).radius*(2*a^i) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (((v n).cellRadii hi).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha.le (shrink_lt q).le
        (Nat.le_add_left _ _)) (v n).radius_pos.le)) zero_le_two
  refine le_of_sq_le_sq ((hn y _ (by positivity) hu).trans ?_) (by positivity)
  have hk' : K^2 = (C+1)*(2:ℝ)^p := Real.sq_sqrt (by positivity)
  have hb₂ : b^2 = a^p := Real.sq_sqrt (by positivity)
  rw [mul_pow,hk',← pow_mul,Nat.mul_comm i,pow_mul,hb₂,Real.mul_rpow (by norm_num)
    (pow_nonneg ha.le _),← Real.rpow_natCast a,← Real.rpow_mul ha.le,mul_comm (i:ℝ) p,
    Real.rpow_mul ha.le,Real.rpow_natCast,mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMaskCompact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

namespace Series
variable (x : Series v z) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hg : Matrices v) (a : TestingScale (windows v z))

include hr hg a

theorem vary_compact (d : ℕ) (f : EuclideanRealL2) {s : ℕ → ℝ} {σ : ℝ}
    (hs : ∀ n, 0 < s n) (hp : 0 < σ)
    (ht : Tendsto (fun n => s n/(v n).time) atTop (𝓝 σ)) :
    Tendsto (fun n => (v n).time • Screen.corr (v n).p.a (s n) ((x.track n).u d f) -
      (windows v z n).view.adjoint (rareEuclideanCorrection hp (x.R d f))) atTop (𝓝 0) := by
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hb (n) : ‖((x.track n).u d f:UnitTorusL2)‖ ≤ (10*q.setup.δ)⁻¹*‖f‖ :=
    ((x.track n).level d).output.le_of_opNorm_le
      (((x.track n).level d).output_bound hd ((x.track n).prior d)) f
  have hn := Window.free_compact a.period hs hp ht (fun n => (x.track n).u_real (hr n) d f)
    hb (fun k => (x.limits d).weak k f) (fun _ => x.vary_tight hr (small_radius a) f d)
  obtain ⟨G,hG,hg,ha⟩ := hg
  let D n := Screen.corr (matrixHeat (G n) (hG n)) (s n) -
    freeCorrection 1 (s n) zero_lt_one (hs n)
  have hm : Tendsto (fun n => (v n).time * ‖D n‖ * ((10*q.setup.δ)⁻¹*‖f‖)) atTop (𝓝 0) := by
    simpa only [D,zero_mul] using (scaled_corr hG hg hs
      (fun n => (windows v z n).pos) hp ht).mul_const ((10*q.setup.δ)⁻¹*‖f‖)
  refine hn.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hm)
  have h : (windows v z n).t = (v n).time := rfl
  have hp' : 0 < (v n).time := (windows v z n).pos
  rw [dist_comm,dist_eq_norm,sub_sub_sub_cancel_right,h,← smul_sub,
    ← ContinuousLinearMap.sub_apply,norm_smul,Real.norm_of_nonneg hp'.le,ha,mul_assoc]
  refine mul_le_mul_of_nonneg_left (((D n).le_opNorm _).trans ?_) hp'.le
  exact mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _)

end Series
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter Method
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMaskBall : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}



open Mass

namespace Series

theorem vary_ball_uniform (x : Series v z) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop) (k : RareWeakPDETest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ d j : ℕ, ∀ (y : UnitTorus) (w : ℝ),
      Real.sqrt ((x.track n).level (d+j)).s ≤ w →
      ‖restrictedTorusL2 (Metric.closedBall y w) Metric.isClosed_closedBall.measurableSet
        (x.inverseLift d (j,n) k.asLp)‖ ≤ C*(w^2/(v n).time) := by
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  obtain ⟨κ,hk⟩ := slope hd
  obtain ⟨A,hA⟩ := k.compact.exists_bound_of_continuous k.smooth.continuous
  have ha := (norm_nonneg _).trans (hA 0)
  have hg := greenCost_nonneg hd κ 1
  have ht : Tendsto (fun n => (v n).radius) atTop (𝓝 0) := by
    have hh := ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hp).inv_tendsto_atTop.sqrt
    rw [Real.sqrt_zero] at hh
    refine hh.congr' (.of_forall fun n => ?_)
    change Real.sqrt (((windows v z n).L^2)⁻¹) = _
    rw [Window.inv_sq]
    rfl
  have ht' := ht.const_mul (2*Real.pi)
  rw [mul_zero] at ht'
  refine ⟨49*(greenCost (10*q.setup.δ) κ 1*(16*A)),by positivity,?_⟩
  filter_upwards [eventually_support_subset_rareCenteredOpenCell hp k,
    ht.eventually (ge_mem_nhds zero_lt_one),ht'.eventually (ge_mem_nhds zero_lt_one)]
    with n hs hu hπ
  intro d j y w hw
  let b := v n
  let t := x.track n
  let η := Real.sqrt (t.level (d+j)).s
  have hη : 0 < η := Real.sqrt_pos.mpr (t.level (d+j)).stage.pos
  have he : (t.level (d+j)).s = η^2 := (Real.sq_sqrt (t.level (d+j)).stage.pos.le).symm
  have hη' : η ≤ b.radius := Real.sqrt_le_sqrt (t.prior _)
  have hj : b.j-(d+j) < b.p.r.k := (Nat.sub_le _ _).trans_lt b.inside
  obtain ⟨G,hG,hD,hA'⟩ := (hr n).represent (b.j-(d+j))
  have h : Decay.Prepared (t.medium (d+j)).U η heatCost := (hr n).prepared hj (z n) hη
    (((b.p.r.step _ hj).1.trans_eq (t.medium_time (d+j)).symm).trans_eq he)
  let a := windows v z n
  have h₀ : ∀ᵐ u ∂(volume : Measure UnitTorus), ‖a.view.adjoint k.asLp u‖ ≤ a.t⁻¹*A := by
    filter_upwards [a.test_lift k hs] with u hu
    rw [hu,a.testC_eq k hs,Complex.norm_real,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr a.pos.le)]
    exact mul_le_mul_of_nonneg_left (hA _) (inv_nonneg.mpr a.pos.le)
  refine (normalized_ball (t.medium (d+j)) he hη (hη'.trans hu)
    ((mul_le_mul_of_nonneg_left hη' (by positivity)).trans hπ) hA' hD hk hd h
    (mul_nonneg (inv_nonneg.mpr a.pos.le) ha) _ h₀ y hw).trans_eq ?_
  change _ = _ * (w^2 / a.t)
  ring

end Series
end Critical.Shield.Alarm
end
