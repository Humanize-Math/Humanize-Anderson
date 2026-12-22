import PaperAlignment.ShapeMasksTight

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMaskReserve : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Series
variable {x : Series v z} {a : TestingScale (windows v z)}

variable (x : Series v z) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hg : Matrices v) (a : TestingScale (windows v z))

include hr hg

theorem vary_gain (d : ℕ) (f : EuclideanRealL2) (k : RareWeakPDETest)
    {ε : ℝ} (he : ‖x.R d f-k.asLp‖ < ε)
    (hs : a.frozen) :
    ∀ᶠ p in rareIteratedLimit,
      ‖a.τ p • Screen.corr (v p.2).p.a (a.τ p) ((x.track p.2).u d f) -
        a.τ p • Screen.corr (v p.2).p.a (a.τ p) ((windows v z p.2).view.adjoint k.asLp)‖ < ε := by
  apply Filter.eventually_curry_iff.mpr
  filter_upwards [hs] with j hj
  obtain ⟨σ,hσ,hτ⟩ := hj
  let G := rareEuclideanCorrection hσ
  let y := x.R d f-k.asLp
  let t (n : ℕ) := (v n).time
  let T (n : ℕ) := Screen.corr (v n).p.a (a.τ (j,n))
  let p (n : ℕ) := (windows v z n).view.adjoint
  let u (n : ℕ) := ((x.track n).u d f:UnitTorusL2)
  have hc := x.vary_compact hr hg a d f (fun n => a.positive (j,n)) hσ hτ
  obtain ⟨A,hA,hg,ha⟩ := hg
  have hk := Window.scaled_strong a.period hA hg (fun n => ha n)
    (fun n => a.positive (j,n)) hσ hτ k
  have hm : Tendsto (fun n => (t n • T n (u n) - t n • T n (p n k.asLp)) -
      p n (G y)) atTop (𝓝 0) := by
    have hh := hc.sub hk
    rw [sub_zero] at hh
    refine hh.congr' (.of_forall fun n => ?_)
    dsimp only [y]
    rw [map_sub,map_sub,sub_sub_sub_comm]
    rfl
  have hn := hτ.mul (hm.norm.add_const ‖G y‖)
  rw [norm_zero,zero_add] at hn
  have hb : σ * ‖G y‖ < ε :=
    (mul_le_mul_of_nonneg_left (G.le_of_opNorm_le (rareEuclideanCorrection_norm_le hσ) y)
      hσ.le).trans_lt ((mul_inv_cancel_left₀ hσ.ne' _).trans_lt he)
  filter_upwards [hn.eventually (gt_mem_nhds hb)] with n hn
  have ht : 0 < t n := (windows v z n).pos
  have ha := a.positive (j,n)
  let w := t n • T n (u n) - t n • T n (p n k.asLp)
  have hy : ‖w‖ ≤ ‖w-p n (G y)‖+‖G y‖ :=
    calc
      _ = ‖w-p n (G y) + p n (G y)‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl ((windows v z n).lift_norm _))
  change ‖a.τ (j,n) • T n (u n) - a.τ (j,n) • T n (p n k.asLp)‖ < ε
  have hq : a.τ (j,n) • T n (u n) - a.τ (j,n) • T n (p n k.asLp) =
      (a.τ (j,n)/t n) • w := by
    unfold w
    rw [smul_sub,smul_smul,smul_smul,div_mul_cancel₀ _ ht.ne']
  rw [hq,norm_smul,Real.norm_of_nonneg (div_pos ha ht).le]
  exact (mul_le_mul_of_nonneg_left hy (div_pos ha ht).le).trans_lt hn

theorem vary_reserve (d : ℕ) (f : EuclideanRealL2) (hs : a.frozen) :
    Tendsto (fun p => a.τ p • Screen.corr (v p.2).p.a (a.τ p) ((x.track p.2).u d f) -
      (windows v z p.2).view.adjoint (x.R d f)) rareIteratedLimit (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hq : 0 < ε/3 := by positivity
  obtain ⟨k,hk⟩ := denseRange_rareWeakPDETest_asLp.exists_dist_lt (x.R d f) hq
  rw [dist_eq_norm] at hk
  have ht := a.small.mul_const (2*TestingScale.energy k)
  rw [zero_mul] at ht
  filter_upwards [x.vary_gain hr hg a d f k hk hs,iterated_second.eventually (a.ready k),
    ht.eventually (gt_mem_nhds hq)] with p hp ha ht
  obtain ⟨u,hu,_,_,hb⟩ := ha
  let c := Screen.corr (v p.2).p.a (a.τ p)
  let r := (windows v z p.2).view.adjoint
  let t := (windows v z p.2).t
  have hh : ‖a.τ p • c (r k.asLp) - r k.asLp‖ ≤ ε/3 := by
    have hu' : (u:UnitTorusL2) = r k.asLp := hu
    have hx := HalfMask.corr_error (a.positive p) (v p.2).p.a u
    have ht' : 0 < t := (windows v z p.2).pos
    have hs' := a.positive p
    have he := mul_le_mul_of_nonneg_left hb (div_nonneg hs'.le ht'.le)
    rw [← mul_assoc,div_mul_cancel₀ _ ht'.ne'] at he
    have hm := norm_smul (a.τ p) (c u - (a.τ p)⁻¹ • (u:UnitTorusL2))
    rw [smul_sub,smul_inv_smul₀ hs'.ne',Real.norm_of_nonneg hs'.le] at hm
    rw [← hu',hm]
    exact (mul_le_mul_of_nonneg_left hx hs'.le).trans (by linarith only [he,ht])
  have hy : ‖r k.asLp-r (x.R d f)‖ ≤ ε/3 := by
    rw [norm_sub_rev,← map_sub]
    exact ((windows v z p.2).lift_norm _).trans hk.le
  rw [dist_zero_right]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (a.τ p • c (r k.asLp)) _).trans_lt ?_
  refine (add_lt_add_of_lt_of_le hp
    ((norm_sub_le_norm_sub_add_norm_sub _ (r k.asLp) _).trans (add_le_add hh hy))).trans_eq ?_
  ring

end Series
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMaskBounded : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


private theorem vary_bare_graph {Z : Type} [MeasurableSpace Z] (p : Sample Z)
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

namespace Series
variable (x : Series v z) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    {J : ℕ} (hj : ∀ᶠ n in atTop, (v n).j ≤ J)

include hr hj

theorem vary_bounded_graph (d : ℕ) (f : EuclideanRealL2) :
    ∃ C : ℝ, ∀ᶠ n in atTop, (v n).time*‖bareDomainOperator 1 ((x.track n).u d f)‖ ≤ C := by
  let G := 1+q.setup.g
  let A := (1+(10*q.setup.δ)⁻¹)*‖f‖
  let Y := G^d*(G^(J+1)*q.setup.potential)
  let Z := (10*q.setup.δ)⁻¹*‖f‖
  refine ⟨2*(A+Y*Z),?_⟩
  filter_upwards [hj] with n hn
  let w := windows v z n
  let r := x.track n
  let k := (v n).j-d
  let p := (v n).p.pre k
  let u := r.u d f
  let t := (v n).time
  have ht : 0 < t := w.pos
  have he : G^d > 0 := pow_pos (add_pos zero_lt_one q.setup.ratio) _
  have hb : t*‖p.A (z n) u‖ ≤ A := by
    have hh := r.source_bound d f
    rw [r.Hamiltonian] at hh
    have hi : w.L^2 = t⁻¹ := by rw [show t = (w.L^2)⁻¹ from w.inv_sq.symm,inv_inv]
    rw [← le_inv_mul_iff₀ ht,← hi]
    exact hh
  have hy : t*‖p.V (z n)‖ ≤ Y := by
    have hl := r.bottom d
    rw [r.exact_time] at hl
    have hu := (hr n).bounded_steps k ((Nat.sub_le _ _).trans_lt (v n).inside) J
      ((Nat.sub_le _ _).trans hn) (z n)
    unfold Y
    rw [← inv_mul_le_iff₀ he,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans hu
  refine (mul_le_mul_of_nonneg_left (vary_bare_graph p (z n) u) ht.le).trans ?_
  rw [← mul_assoc,mul_comm _ (2:ℝ),mul_assoc,mul_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add hb
    (mul_le_mul hy (x.bound d f n) (norm_nonneg _) ((mul_nonneg ht.le (norm_nonneg _)).trans hy)))
    zero_le_two

theorem vary_raw_strong (hg : Matrices v) (a : TestingScale (windows v z))
    (d : ℕ) (f : EuclideanRealL2) (hs : a.frozen) :
    Tendsto (fun p => ((x.track p.2).u d f:UnitTorusL2) - x.distorted d a true p (x.R d f))
      rareIteratedLimit (𝓝 0) := by
  obtain ⟨C,hC⟩ := x.vary_bounded_graph hr hj d f
  let y (p : ℕ × ℕ) := a.τ p • Screen.corr (v p.2).p.a (a.τ p) ((x.track p.2).u d f)
  have hh : Tendsto (fun p => y p-((x.track p.2).u d f:UnitTorusL2))
      rareIteratedLimit (𝓝 0) := by
    have ht := a.small.mul_const (2*C)
    rw [zero_mul] at ht
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (.of_forall fun _ => norm_nonneg _) ((iterated_second.eventually hC).mono fun p hp => ?_) ht)
    let u := (x.track p.2).u d f
    let c := Screen.corr (v p.2).p.a (a.τ p)
    have ht' : 0 < (v p.2).time := (windows v z p.2).pos
    have hs' := a.positive p
    have he := mul_le_mul_of_nonneg_left hp (div_nonneg hs'.le ht'.le)
    rw [← mul_assoc,div_mul_cancel₀ _ ht'.ne'] at he
    have hm := norm_smul (a.τ p) (c u - (a.τ p)⁻¹ • (u:UnitTorusL2))
    rw [smul_sub,smul_inv_smul₀ hs'.ne',Real.norm_of_nonneg hs'.le] at hm
    change ‖a.τ p • c u - (u:UnitTorusL2)‖ ≤ a.τ p/(v p.2).time*(2*C)
    rw [hm]
    exact (mul_le_mul_of_nonneg_left (HalfMask.corr_error hs' _ _) hs'.le).trans
      (by linarith only [he])
  have ht := ((x.vary_reserve hr hg a d f hs).sub hh).sub (a.remove_all (x.R d f))
  rw [sub_zero,sub_zero] at ht
  refine ht.congr' (.of_forall fun p => ?_)
  dsimp only [y]
  rw [sub_sub_sub_cancel_left,sub_sub_sub_cancel_right]
  rfl

end Series
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMaskDirect : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Series
variable (x : Series v z) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    {J : ℕ} (hj : ∀ᶠ n in atTop, (v n).j ≤ J)

include hr hj

theorem vary_finite_cost (b : Sparse W v z) (d : ℕ) (f : EuclideanRealL2)
    (a : TestingScale (windows v z)) (k : RareWeakPDETest) :
    ∃ r : ℕ → ℝ, Summable r ∧
      ∀ᶠ p in rareIteratedLimit, ∀ i < p.1, ‖x.cost d f a true k i p‖ ≤ r i := by
  let C (i : ℕ) := Real.sqrt q.setup.M/(shrink q*shrink q^(d+i))
  let D := (10*q.setup.δ)⁻¹*‖f‖
  let r (i : ℕ) := if i < J then C i*‖k.asLp‖ * (C i*D) else 0
  have hs : Summable r := summable_of_ne_finset_zero (s := Finset.range J)
    (fun i hi => if_neg (mt Finset.mem_range.mpr hi))
  refine ⟨r,hs,?_⟩
  filter_upwards [iterated_second.eventually hj,(x.rawMobile d a).size] with p hp ha i _
  rw [x.vary_cost_half d f a true hr b]
  let T := (v p.2).half W (b.regular p.2) (z p.2) (d+i)
  by_cases hi : i < J
  · have hb : ‖T‖ ≤ C i := (v p.2).half_norm _ _ _
    have hc : ‖x.distorted d a true p k.asLp‖ ≤ ‖k.asLp‖ :=
      ((x.distorted d a true p).le_of_opNorm_le ha _).trans_eq (one_mul _)
    have hh := (norm_nonneg _).trans hb
    rw [show r i = _ from if_pos hi]
    refine (norm_inner_le_norm _ _).trans ?_
    exact mul_le_mul ((T.le_of_opNorm_le hb _).trans (mul_le_mul_of_nonneg_left hc hh))
      ((T.le_of_opNorm_le hb _).trans (mul_le_mul_of_nonneg_left (x.bound d f p.2) hh))
      (norm_nonneg _) (mul_nonneg hh (norm_nonneg _))
  · have he : ¬ d+i < (v p.2).j := fun h =>
      hi ((Nat.le_add_left _ _).trans_lt (h.trans_le hp))
    rw [(v p.2).half_empty _ he]
    simp [r,hi]

def vary_direct (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    {J : ℕ} (hj : ∀ᶠ n in atTop, (v n).j ≤ J) (hg : Matrices v) (b : Sparse W v z) (d : ℕ) (f h : EuclideanRealL2)
    (a : TestingScale (windows v z)) (hs : a.frozen)
    (hp : ∀ k, Tendsto (x.bulk d f a true k) rareIteratedLimit
      (𝓝 (∫ y, h y*k.value y*(x.R d f) y))) :
    x.Moving d f a true h where
  toMobile := x.rawMobile d a
  strong := x.vary_raw_strong hr hj hg a d f hs
  potential := hp
  defect := by
    intro k
    refine tendsto_const_nhds.congr' (.of_forall fun p => ?_)
    dsimp only
    simp only [loss,moved,Track.adjusted,if_true,sub_self,inner_zero_left,Complex.zero_re]
  bound := x.vary_finite_cost hr hj b d f a

end Series
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMaskStrong : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Series

variable {x : Series v z} {a : TestingScale (windows v z)}

theorem Aligned.vary_strong (b : x.Aligned d a)
    (hr : ∀ n, (v n).p.Origin W (χ n) L B) (hg : Matrices v)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (hc : x.Charges d f) :
    Tendsto (fun p => ((x.track p.2).u d f:UnitTorusL2) - x.distorted d a false p (x.R d f))
      rareIteratedLimit (𝓝 0) := by
  let D := 10*q.setup.δ
  have hm := (((a.small.mul_const ((1+D⁻¹)*‖f‖)).add (hc.vanish b)).add
    (x.vary_reserve hr hg a d f (b.frozen hj)).norm).const_mul D⁻¹
  rw [zero_mul,zero_add,norm_zero,zero_add,mul_zero] at hm
  have ht : Tendsto (fun p => ((x.track p.2).u d f:UnitTorusL2) -
      x.inverseLift d p (x.R d f)) rareIteratedLimit (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
      (fun _ => norm_nonneg _) (fun p => ?_) hm)
    rw [b.time p]
    exact (x.track p.2).normalized_loss (hr p.2) d p.1 f _
  have hh := ht.sub (b.vary_approx hr (x.R d f))
  rw [sub_zero] at hh
  exact hh.congr' (.of_forall fun p => sub_sub_sub_cancel_right _ _ _)

end Series
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMaskPrice : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

private theorem vary_scale_price {a w r M K T U F z : ℝ} (ha : 0 < a) (hw : 0 < w)
    (hr : 0 ≤ r) (hM : 0 ≤ M) (hK : 0 ≤ K) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hF : 0 ≤ F) (ht : T ≤ Real.sqrt M/(a*w))
    (hz : z ≤ T^2 * (K * (F*w^2) * r + U * (r*w^2))) :
    z ≤ (F+U)*((M/a^2*(K+1))*r) := by
  refine hz.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT ht 2)
    (by positivity)).trans ?_)
  rw [div_pow,Real.sq_sqrt hM]
  calc
    _ = M/a^2*((K*F+U)*r) := by field_simp; ring
    _ ≤ M/a^2*(((F+U)*(K+1))*r) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by nlinarith only [hF,mul_nonneg hK hU]) hr) (by positivity)
    _ = _ := by ring

namespace Series
variable (x : Series v z)

theorem vary_prices (hr : ∀ n, (v n).p.Origin W (χ n) L B) (sp : Sparse W v z)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (d : ℕ) (f : EuclideanRealL2) :
    ∃ r : ℕ → ℝ, Summable r ∧ (∀ i, 0 ≤ r i) ∧ ∀ i : ℕ, ∀ᶠ n in atTop,
      let T := (v n).half W (sp.regular n) (z n) (d+i)
      ∀ (k : UnitTorusL2) {F U : ℝ}, 0 ≤ F → ‖k‖ ≤ U →
        (∀ y, ‖HalfMask.cut y (2*(v n).cellRadius (d+i)) k‖ ≤ F*(shrink q^(d+i))^2) →
        ‖⟪T k,T ((x.track n).u d f)⟫_ℝ‖ ≤ (F+U)*r i := by
  obtain ⟨s,hs,hp,he⟩ := x.vary_small_mass hr sp.large d f
  obtain ⟨K₀,hK₀⟩ := sp.bounded
  let K := max K₀ 0
  have hK : 0 ≤ K := le_max_right _ _
  have ha := shrink_pos q
  have hM := q.setup.nonneg
  refine ⟨fun i => (q.setup.M/shrink q^2*(K+1))*s i,hs.mul_left _,fun i =>
    mul_nonneg (by positivity) (hp i).le,fun i => ?_⟩
  let w := shrink q^(d+i)
  have hw : 0 < w := pow_pos ha _
  obtain ⟨c,hc⟩ := x.vary_localize hr sp.small f (mul_pos (hp i) (sq_pos_of_pos hw))
  filter_upwards [hc,he i,hK₀,hj.eventually (eventually_gt_atTop (d+i)),
    sp.large.eventually (eventually_gt_atTop (|c.width|/(shrink q*w)+2))]
    with n hn hm hk hi hℓ T k F U hF hU hv
  have hu := (norm_nonneg _).trans hU
  have hh := (v n).local_pair (W := W) (sp.regular n) (z n) (d+i) c
    ((x.track n).u d f) (hp i).le ((hk _ ((v n).prev_lt hi)).trans (le_max_left _ 0))
    ((v n).relative_width c hi hℓ) (hm hi) (hn.2 d)
  refine vary_scale_price ha hw (hp i).le hM hK (norm_nonneg T) hu hF
    ((v n).half_norm _ _ _) ?_
  refine (hh.2 k (mul_nonneg hF (sq_nonneg _)) hv).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hU
    (mul_nonneg (hp i).le (sq_nonneg _)))) (sq_nonneg _)

end Series
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMaskCharges : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Series
variable (x : Series v z)

theorem vary_charges (hr : ∀ n, (v n).p.Origin W (χ n) L B) (sp : Sparse W v z)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (d : ℕ) (f : EuclideanRealL2) :
    x.Charges d f := by
  obtain ⟨r,hs,hp,he⟩ := x.vary_prices hr sp hj d f
  refine ⟨fun i => 2*r i,hs.mul_left _,fun i => ?_⟩
  filter_upwards [he i,hj.eventually (eventually_gt_atTop (d+i))] with n hn hi
  let t := (v n).time
  let s := ((x.track n).level (d+i+1)).s
  let e := (shrink q^(d+i))^2
  let u := (x.track n).cell d i f
  have ht : 0 < t := (windows v z n).pos
  have h₀ : 0 ≤ e := sq_nonneg _
  have h₁ : e ≤ 1 := pow_le_one₀ (pow_nonneg (shrink_pos q).le _)
    (pow_le_one₀ (shrink_pos q).le (shrink_lt q).le)
  have he' : s ≤ t*e := by
    have hh := (v n).relative_size hi
    rw [Visit.cellRadius,Real.sq_sqrt ((v n).p.r.pos _).le] at hh
    unfold s
    rw [Track.exact_time]
    exact hh
  have hR : ‖e • u‖ = e*‖u‖ := by rw [norm_smul,Real.norm_of_nonneg h₀]
  have h := hn (e • u) (norm_nonneg u) (hR.trans_le
    (mul_le_of_le_one_left (norm_nonneg _) h₁)) (fun y =>
      (norm_restrictedTorusL2_le_global _ _ _).trans_eq (hR.trans (mul_comm _ _)))
  rw [(v n).half_pair (sp.regular n) (hr n)] at h
  change ‖t*(⟪e • u,u⟫_ℂ).re‖ ≤ (‖u‖+‖u‖)*r i at h
  rw [← real_pair,real_inner_smul_left,real_inner_self_eq_norm_sq,
    Real.norm_of_nonneg (by positivity)] at h
  change s*‖u‖ ≤ 2*r i
  rcases (norm_nonneg u).eq_or_lt with hz|hz
  · rw [← hz,mul_zero]
    exact mul_nonneg zero_le_two (hp _)
  apply le_of_mul_le_mul_right _ hz
  calc
    _ = s*‖u‖^2 := by ring
    _ ≤ t*e*‖u‖^2 := mul_le_mul_of_nonneg_right he' (sq_nonneg _)
    _ = t*(e*‖u‖^2) := mul_assoc _ _ _
    _ ≤ _ := h.trans_eq (by ring)

end Series
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMaskCosts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


private theorem vary_cut_add (y : UnitTorus) (r : ℝ) (u v : UnitTorusL2) :
    ‖HalfMask.cut y r u‖ ≤ ‖HalfMask.cut y r v‖ + ‖u-v‖ := by
  let S := Metric.closedBall y r
  have he (f : UnitTorusL2) : ⇑(HalfMask.cut y r f) =ᵐ[(volume : Measure UnitTorus)]
      S.indicator f := by unfold HalfMask.cut; exact MemLp.coeFn_toLp _
  rw [add_comm]
  refine (sub_le_iff_le_add.mp (norm_sub_norm_le (HalfMask.cut y r u)
    (HalfMask.cut y r v))).trans (add_le_add ?_ le_rfl)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [he u,he v,Lp.coeFn_sub u v,
    Lp.coeFn_sub (HalfMask.cut y r u) (HalfMask.cut y r v)] with z hu hv hh hz
  rw [hz,Pi.sub_apply,hu,hv,hh,Pi.sub_apply]
  by_cases hs : z ∈ S
  · rw [Set.indicator_of_mem hs,Set.indicator_of_mem hs]
  · rw [Set.indicator_of_not_mem hs,Set.indicator_of_not_mem hs,sub_zero,norm_zero]
    exact norm_nonneg _

namespace Series.Aligned
variable {x : Series v z} {a : TestingScale (windows v z)}
    (b : x.Aligned d a) (hr : ∀ n, (v n).p.Origin W (χ n) L B)

include b hr

theorem vary_mass (k : RareWeakPDETest) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ᶠ n in atTop, ∀ j i : ℕ, i < j → d+i < (v n).j →
      ∀ y, ‖HalfMask.cut y (2*(v n).cellRadius (d+i))
        (x.distorted d a false (j,n) k.asLp)‖ ≤ F*(shrink q^(d+i))^2 := by
  obtain ⟨C,hC,hc⟩ := x.vary_ball_uniform hr a.period k
  let D := 10*q.setup.δ
  let E := TestingScale.energy k
  have hd : 0 < D := mul_pos (by norm_num) q.setup.pos
  have hE : 0 ≤ E := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have ha := b.pos
  refine ⟨4*C+(4+a.α)/D*E,by positivity,?_⟩
  filter_upwards [hc,a.ready k] with n hn hm j i hij hi y
  let w := (v n).cellRadius (d+i)
  let t := (v n).time
  let s := ((x.track n).level (d+j)).s
  let e := (shrink q^(d+i))^2
  have ht : 0 < t := (windows v z n).pos
  have hw : 0 < w := (v n).cellRadius_pos _
  have hs : s ≤ w^2 := by
    unfold s w
    rw [Visit.cellRadius,Real.sq_sqrt ((v n).p.r.pos _).le,Track.exact_time]
    exact (v n).p.r.increasing (Nat.succ_le_succ (Nat.sub_le_sub_left
      (show d+i+1 ≤ d+j by omega) _))
      ((Nat.succ_le_succ (Nat.sub_le _ _)).trans (v n).inside)
  have hlo : Real.sqrt s ≤ 2*w :=
    ((Real.sqrt_le_sqrt hs).trans_eq (Real.sqrt_sq hw.le)).trans (by linarith only [hw])
  have hrw : w^2 ≤ t*e := (v n).relative_size hi
  refine (vary_cut_add y _ _ (x.inverseLift d (j,n) k.asLp)).trans ?_
  rw [add_mul]
  refine add_le_add ((hn d j y _ hlo).trans ?_) ?_
  · rw [mul_comm (4:ℝ) C,mul_assoc]
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ ht).mpr ?_) hC
    change (2*w)^2 ≤ 4*e*t
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hrw (sq_nonneg _)).trans_eq (by ring)
  obtain ⟨u,hu,_,_,hb⟩ := hm
  let r := (x.track n).medium (d+j)
  obtain ⟨G,hG,hk,_⟩ := (hr n).reference ((v n).j-(d+j))
  have hh := r.test_approx hG (hk.trans (matrixKinetic_eq_heat hG)) hd b.pos.le u
  rw [hu] at hh
  rw [b.apply]
  refine hh.trans ?_
  rw [mul_assoc ((4+a.α)/D)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hh' : t * ‖bareDomainOperator 1 u‖ ≤ E := hb
  refine (mul_le_mul_of_nonneg_right (hs.trans hrw) (norm_nonneg _)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hh' (sq_nonneg _)

theorem vary_costs (sp : Sparse W v z) (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (f : EuclideanRealL2) (k : RareWeakPDETest) :
    ∃ r : ℕ → ℝ, Summable r ∧
      ∀ᶠ p in rareIteratedLimit, ∀ i < p.1, ‖x.cost d f a false k i p‖ ≤ r i := by
  obtain ⟨r,hs,_,he⟩ := x.vary_prices hr sp hj d f
  obtain ⟨F,hF,hf⟩ := b.vary_mass hr k
  let U := Medium.ceiling a.α (10*q.setup.δ)*‖k.asLp‖
  refine ⟨fun i => (F+U)*r i,hs.mul_left _,?_⟩
  filter_upwards [b.vary_size hr,iterated_second.eventually hf,
    show ∀ᶠ p in rareIteratedLimit, ∀ i ∈ Finset.range p.1, d+i < (v p.2).j ∧
      (let T := (v p.2).half W (sp.regular p.2) (z p.2) (d+i)
       ∀ (k : UnitTorusL2) {F U : ℝ}, 0 ≤ F → ‖k‖ ≤ U →
         (∀ y, ‖HalfMask.cut y (2*(v p.2).cellRadius (d+i)) k‖ ≤ F*(shrink q^(d+i))^2) →
         ‖⟪T k,T ((x.track p.2).u d f)⟫_ℝ‖ ≤ (F+U)*r i) from
      Filter.eventually_curry_iff.mpr (.of_forall fun j => (Finset.eventually_all (Finset.range j)).mpr
        fun i _ => (hj.eventually (eventually_gt_atTop (d+i))).and (he i))]
    with p hu h₁ h₂ i hi
  obtain ⟨hj',h⟩ := h₂ i (Finset.mem_range.mpr hi)
  rw [x.vary_cost_half d f a false hr sp]
  exact h _ hF ((x.distorted d a false p).le_of_opNorm_le hu _) (h₁ p.1 i hi hj')

end Series.Aligned
end Critical.Shield.Alarm
end
