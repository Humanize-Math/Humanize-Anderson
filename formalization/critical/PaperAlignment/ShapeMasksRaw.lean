import PaperAlignment.ShapeMasksPaid
import PaperAlignment.ShapeMasksStatistics

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryRawSelected : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Direct
variable {b : Visit (law P : Measure (Space Ω)) scope} {ω : Space Ω} {J : ℕ}

def List.vary_X (a : List) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (χ : ℕ → UnitTorusMollifier) (v : ℕ → Visit (law P : Measure (Space Ω)) scope)
    (n : ℕ) (ω : Space Ω) (j : ℕ) :=
  raw (χ n) (Seed.copy W 0) (v n).p.i (((v n).site.window ω).testC (a.pair j)) ω

structure VaryProfile (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (χ : ℕ → UnitTorusMollifier) (L B : ℝ)
    (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (z : ℕ → Space Ω)
    (h : EuclideanRealL2) (J : ℕ) where
  probes : List
  mass : ℕ → ℝ
  regular : ∀ n, (v n).p.Born W (χ n) L B (mass n)
  bounded : ∀ᶠ n in atTop, (v n).j ≤ J
  negligible : Tendsto (fun n => (v n).time*(mass n-1)) atTop (𝓝 0)
  clean : ∀ᶠ n in atTop, z n ∉ changed (χ n) (Seed.copy W 0) B (v n).p.i
  period : Tendsto (fun n => (windows v z n).L) atTop atTop
  limit : ∀ i, Tendsto (fun n => probes.vary_X W χ v n (z n) i) atTop (𝓝 ⟪probes.test i,h⟫_ℝ)

namespace VaryProfile
variable (a : VaryProfile W χ L B v z h J)

include a in
theorem origin (n : ℕ) : (v n).p.Origin W (χ n) L B := (a.regular n).origin

include a in
theorem bounded₀ : ∀ᶠ n in atTop,
    (v n).time*‖((v n).p.pre 0).V (z n)‖ ≤ price q J :=
  a.bounded.mono fun n hn => initial_bound (a.origin n) hn (z n)

theorem entry (i j : ℕ) :
    let k := a.probes.probe i
    let l := a.probes.probe j
    Tendsto (fun n => pair (v n) (z n) k.asLp l.asLp) atTop (𝓝 (charge h k l.asLp)) := by
  intro k l
  have hh := (a.limit (Nat.pair i j)).sub (a.negligible.mul_const ⟪k.asLp,l.asLp⟫_ℝ)
  rw [zero_mul,sub_zero] at hh
  have he : a.probes.pair (Nat.pair i j) = prod k l := by
    simp only [List.pair,Nat.unpair_pair]
    rfl
  rw [charge_prod,← he]
  refine hh.congr' ?_
  filter_upwards [a.clean,eventually_support_subset_rareCenteredOpenCell a.period k,
    eventually_support_subset_rareCenteredOpenCell a.period l] with n hn hk hl
  dsimp only [List.vary_X]
  rw [he,pair_eq (a.regular n) hn k l hk hl]

include a in
theorem field (k : RareWeakPDETest) (y : EuclideanRealL2) :
    Tendsto (fun n => pair (v n) (z n) k.asLp y) atTop (𝓝 (charge h k y)) := by
  refine extend a.probes a.bounded₀ k h (fun i => ?_) y
  let l := a.probes.probe i
  have he := extend a.probes a.bounded₀ l h (fun j => a.entry i j) k.asLp
  have hs : prod k l = prod l k := by
    unfold prod
    congr 1
    exact mul_comm _ _
  rw [charge_prod,hs,← charge_prod]
  exact he.congr' (.of_forall fun _ => pair_swap _ _)

end VaryProfile
end Direct
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryRawMoving : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Direct
variable {J : ℕ}

private def η (j : ℕ) := (2⁻¹:ℝ)^j

private theorem pair_loss (w : Window) (V : UnitTorusOperator) {K : ℝ} (hb : w.t*‖V‖ ≤ K)
    (k y : EuclideanRealL2) (u : UnitTorusL2) :
    |w.t*(⟪w.view.adjoint k,-V (w.view.adjoint y)⟫_ℂ).re -
      w.t*(⟪w.view.adjoint k,-V u⟫_ℂ).re| ≤ K*‖k‖*‖u-w.view.adjoint y‖ := by
  rw [← mul_sub,← Complex.sub_re,← inner_sub_right,neg_sub_neg,← map_sub,abs_mul,abs_of_pos w.pos]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (norm_inner_le_norm _ _)) w.pos.le).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (w.lift_norm k) (V.le_opNorm _) (norm_nonneg _) (norm_nonneg _)) w.pos.le).trans ?_
  rw [mul_left_comm ‖k‖,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) (norm_nonneg _)

namespace VaryProfile
variable (a : VaryProfile W χ L B v z h J) (hg : Matrices v)

include a hg

theorem potential (x : Series v z) (d : ℕ) (f : EuclideanRealL2) (k : RareWeakPDETest) :
    Tendsto (x.bulk d f (cleanScale a.period) true k) rareIteratedLimit
      (𝓝 (charge h k (x.R d f))) := by
  let s := cleanScale a.period
  have ht := (x.vary_raw_strong a.origin a.bounded hg s d f (cleanScale_frozen a.period)).norm.const_mul
    (price q J*‖k.asLp‖)
  rw [norm_zero,mul_zero] at ht
  refine ((a.field k (x.R d f)).comp iterated_second).congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht)
  have he : ∀ᶠ p in rareIteratedLimit, J ≤ p.1 :=
    Filter.eventually_curry_iff.mpr ((eventually_ge_atTop J).mono fun _ hj => .of_forall fun _ => hj)
  filter_upwards [he,iterated_second.eventually a.bounded₀,iterated_second.eventually a.bounded]
    with p hj hp hb
  have hl : (v p.2).j-(d+p.1) = 0 := Nat.sub_eq_zero_of_le
    (hb.trans (hj.trans (Nat.le_add_left _ _)))
  let w := windows v z p.2
  let u := ((x.track p.2).u d f:UnitTorusL2)
  let V := ((v p.2).p.pre 0).V (z p.2)
  have hm : (x.track p.2).field d p.1 true f = -V u := by
    change -((v p.2).p.pre ((v p.2).j-(d+p.1))).V (z p.2) u = _
    rw [hl]
  have hw : x.distorted d s true p (x.R d f) = w.view.adjoint (x.R d f) :=
    cleanScale_test _ _ _
  rw [Real.dist_eq,Series.bulk,hm,TestingScale.test,cleanScale_test,hw]
  exact pair_loss w V hp k.asLp (x.R d f) u

theorem moved (b : Sparse W v z) (x : Series v z) (d : ℕ) (f : EuclideanRealL2) :
    x.Moved d f h :=
  ⟨id,strictMono_id,cleanScale a.period,true,⟨x.vary_direct a.origin a.bounded hg b d f h
    (cleanScale a.period) (cleanScale_frozen a.period) (a.potential hg x d f)⟩⟩

end VaryProfile
end Direct
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryRawBranch : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Direct
variable {J M : ℝ} {K : ℕ}

namespace VaryStart
variable (b : VaryStart W χ L B v K)

include b in
theorem negligible_time : Tendsto (fun n => (v n).time*(b.c n-1)) atTop (𝓝 0) := by
  let G := (1+q.setup.g)^(K+1)
  have hg : 0 < G := pow_pos (add_pos zero_lt_one q.setup.ratio) _
  have hs := b.negligible.norm.const_mul G
  rw [norm_zero,mul_zero] at hs
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hs)
  let i := (v n).p.i
  have hp : 0 < (v n).time := (v n).p.r.pos ((v n).j+1)
  have hm : micro L B i ≤ i.ε^2 := by
    have hu := Nat.lt_floor_add_one i.length
    have hl := (b.regular n).origin.start.hl
    have hb := (b.regular n).origin.start.hb
    have hm : Real.exp (-2*i.length) = i.ε^2 := by
      rw [neg_mul,Real.exp_neg,← Seed.inv_sq,one_div,inv_inv]
    unfold micro
    exact (div_le_self (Real.exp_pos _).le (by linarith)).trans
      ((Real.exp_le_exp.mpr (by linarith)).trans_eq hm)
  have ht := (few_steps (b.regular n).origin (b.bounded n)).trans
    (mul_le_mul_of_nonneg_left hm hg.le)
  rw [norm_mul,norm_mul,Real.norm_of_nonneg hp.le,Real.norm_of_nonneg (sq_nonneg _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

def picked (b : VaryStart W χ L B v K) (hr : ∀ n, (v n).p.Origin W (χ n) L B) (hl : Tendsto (length v) atTop atTop)
    (a : List) {ρ : ℕ → ℕ} {bad : ℕ → ℕ → Set (Space Ω)}
    (he : Along a.test (a.vary_X W χ v) bad ρ z h) (hf : VaryFocus hr ρ z) :
    VaryProfile W (χ ∘ ρ) L B (v ∘ ρ) z h K where
  probes := a
  mass := b.c ∘ ρ
  regular n := b.regular (ρ n)
  bounded := .of_forall fun n => b.bounded (ρ n)
  negligible := b.negligible_time.comp he.mono.tendsto_atTop
  clean := hf.clean
  period := by
    have hh := Visit.period (b := v ∘ ρ) (hl.comp he.mono.tendsto_atTop)
      (fun n => (hr (ρ n)).high)
    simpa only [one_div] using hh
  limit := he.limit

include b in
theorem identified (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hl : Tendsto (length v) atTop atTop) (hg : Matrices v)
    (a : List) (bad : ℕ → ℕ → Set (Space Ω)) (J : ℝ) :
    VaryByMasks hr a.test (a.vary_X W χ v) bad J := by
  constructor
  · intro ρ ω h he hf x _ y _ _
    exact (b.picked hr hl a he hf).moved (hg.sub he.mono) (hf.sparse hl he.mono) x 0 y
  · intro ρ ω h he hf x _ e _
    refine ⟨(b.picked hr hl a he hf).moved (hg.sub he.mono) (hf.sparse hl he.mono) x 0 _,?_⟩
    intro ht
    obtain ⟨n,hn⟩ := (ht.eventually (eventually_gt_atTop K)).exists
    exact (not_lt.mpr (b.bounded (ρ n)) hn).elim

end VaryStart
end Direct
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryRawPriced : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Direct
variable {K : ℕ} {M J : ℝ}

open Method.PointCut.Look (OnSegment)

theorem VaryStart.priced (hχ : OnSegment χ φ ψ) (b : VaryStart W χ L B v K)
    (u : Family m) (r : Reference v)
    (hl : Tendsto (length v) atTop atTop) (hm : Tendsto (margin v) atTop (𝓝 M))
    (hM : 0 < M) (hs : ∀ n, (v n).Trusted) (hx : ∀ n, (v n).site.microscopic)
    (hT : TalentiSharpSobolev4) (hH : 103 < m.H) (hj : 1 ≤ J)
    (hJ : 8*(10*q.setup.δ)*J < 1/100) : Priced v := by
  obtain ⟨k⟩ := exists_list
  have hr (n) := (b.regular n).origin
  let y : Faults v M := ⟨fun _ _ => ∅,fun _ =>
    ⟨rate M+1,lt_add_one _,.of_forall fun _ => (measure_empty).trans_le bot_le⟩⟩
  have hh := b.identified hr hl r.matrices k y.bad J
  obtain ⟨c,hc⟩ := (hh.identified hT hl r.matrices).equations (b := y) hχ u r.matrices hl hm hs
  have hv := limit_strength (v := observations v) hl (fun n => (v n).inside)
    (fun n => ((v n).p.r.pos 0).trans_eq (v n).p.r.start) (.of_forall hx) hm hM r.G r.near r.clock
  let ω := Classical.choice (Measure.nonempty_of_neZero (law P : Measure (Space Ω)))
  let w n := (v n).site.window ω
  have hp : Tendsto (fun n => (w n).L) atTop atTop := by
    simpa only [one_div] using Visit.period hl (fun n => (hr n).high)
  let d := vary_rawProjections χ (Seed.copy W 0) (fun n => (v n).p.i) hl hm hM hv
    k.test (k.ψ w) (k.size hp) c.bad c.negligible
  have he : d.X = k.vary_X W χ v := rfl
  rw [← he] at hc
  exact Equations.estimate (b := v) d hc
    (fun n z => (hr n).reflects _ z ((v n).p.r.pos _)) hT hH hj hJ

end Direct
end Critical.Shield.Alarm
end
