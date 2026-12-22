import PaperAlignment.KineticCompact
import Critical.AlarmMaskEvidence

/-! The earlier resolvent and its frozen-time reserve with moving principal part. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Seed Shield.Alarm.Series
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance movingReserveBaseUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100



variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {e V : EuclideanRealL2} {J : ℝ}

variable {F : KineticMatrix} (h : F.det ≠ 0) (x : Series v z)

variable (hr : ∀ n, (v n).p.Origin W φ L B)
    (hg : CubeMatrices F v) (a : TestingScale (windows v z))

include h hr hg

theorem gain (d : ℕ) (f : EuclideanRealL2) (k : RareWeakPDETest)
    {ε : ℝ} (he : ‖x.R d f-k.asLp‖ < ε)
    (hs : a.frozen) :
    ∀ᶠ p in rareIteratedLimit,
      ‖a.τ p • Screen.corr (v p.2).p.a (a.τ p) ((x.track p.2).u d f) -
        a.τ p • Screen.corr (v p.2).p.a (a.τ p) ((windows v z p.2).view.adjoint k.asLp)‖ < ε := by
  apply Filter.eventually_curry_iff.mpr
  filter_upwards [hs] with j hj
  obtain ⟨σ,hσ,hτ⟩ := hj
  let G := correction h hσ
  let y := x.R d f-k.asLp
  let t (n : ℕ) := (v n).time
  let T (n : ℕ) := Screen.corr (v n).p.a (a.τ (j,n))
  let p (n : ℕ) := (windows v z n).view.adjoint
  let u (n : ℕ) := ((x.track n).u d f:UnitTorusL2)
  have hc := compact_series h x hr hg a d f (fun n => a.positive (j,n)) hσ hτ
  obtain ⟨A,hA,hg,ha⟩ := hg
  have hk := Transfer.scaled_strong h (windows v z) a.period hA hg
    (fun n => a.positive (j,n)) hσ hτ k.asLp
  have ha' (n) : (windows v z n).a = matrixHeat (A n) (hA n) := ha n
  simp_rw [← ha'] at hk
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
    (mul_le_mul_of_nonneg_left (G.le_of_opNorm_le (correction_bound h hσ) y)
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
  filter_upwards [gain h x hr hg a d f k hk hs,iterated_second.eventually (a.ready k),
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


end Critical.Modes.Anisotropic
