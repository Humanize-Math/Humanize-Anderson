import Critical.AlarmMaskCompact

/-! Compactness at positive relative time, followed by shrinking that
time, recovers the lifted weak limit. No uniformity in the first
passage to the limit is needed. -/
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


def TestingScale.frozen {w : ℕ → Window} (a : TestingScale w) :=
  ∀ᶠ j in atTop, ∃ σ : ℝ, 0 < σ ∧
    Tendsto (fun n => a.τ (j,n)/(w n).t) atTop (𝓝 σ)

namespace Series
variable {x : Series v z} {a : TestingScale (windows v z)}

theorem Aligned.frozen (b : x.Aligned d a) (hj : Tendsto (fun n => (v n).j) atTop atTop) :
    a.frozen := by
  filter_upwards [eventually_ge_atTop 1] with j hj'
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show d+j ≠ 0 by omega)
  refine ⟨x.scale i,x.positive i,?_⟩
  refine (x.ratio hj i).congr' (.of_forall fun n => ?_)
  dsimp only
  have ht : a.τ (j,n) = ((x.track n).level (d+j)).s := b.time _
  rw [ht,hi]
  rfl

variable (x : Series v z) (hr : ∀ n, (v n).p.Origin W φ L B)
    (hg : Matrices v) (a : TestingScale (windows v z))

include hr hg

theorem gain (d : ℕ) (f : EuclideanRealL2) (k : RareWeakPDETest)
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
  have hc := x.compact hr hg a d f (fun n => a.positive (j,n)) hσ hτ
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

theorem reserve (d : ℕ) (f : EuclideanRealL2) (hs : a.frozen) :
    Tendsto (fun p => a.τ p • Screen.corr (v p.2).p.a (a.τ p) ((x.track p.2).u d f) -
      (windows v z p.2).view.adjoint (x.R d f)) rareIteratedLimit (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hq : 0 < ε/3 := by positivity
  obtain ⟨k,hk⟩ := denseRange_rareWeakPDETest_asLp.exists_dist_lt (x.R d f) hq
  rw [dist_eq_norm] at hk
  have ht := a.small.mul_const (2*TestingScale.energy k)
  rw [zero_mul] at ht
  filter_upwards [x.gain hr hg a d f k hk hs,iterated_second.eventually (a.ready k),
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
