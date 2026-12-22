import PaperAlignment.PowerMicroAll
import PaperAlignment.PrefixSmallEarly
import PaperAlignment.PrefixSmallFresh
import PaperAlignment.PrefixSmallHeat
import PaperAlignment.PrefixSmallQuiet

/-! No assumption on the path strictly after the prefix. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixRatioTotalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  [StandardBorelSpace Ω] [Nonempty Ω]
open MeanPath Alarm.OffBall Spatial

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Board Tangent.Even Tangent.Even.Pieces Alarm.OffBall.Source

open private turn_cold_data from Critical.SpatialRestartOrbitTerminalTail
theorem T_small_all_prefix (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) (N Q:ℝ) :
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body) (Y : ℝ),
        Trajectory.Body.Safe β J A x → Through (s.sample x) P Y R →
        ∃ h : s.Room (-A,x,0),
        (∀ j < s.grid.k, s.grid.logPoint (j+1) ≤ Y → ∀ (i : Fin (s.grid.tiles j).n) (y : UnitTorus) (U : Set UnitTorus),
          U ⊆ Metric.closedBall y (Real.sqrt (s.grid.t (j+1))/A^20) →
          Cloud.SmallConclusion ν₀ (rawInfo W U).space (h.alarmCell j i) A N Q) ∧
        ∀ {j : ℕ} {t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
          t ≤ -β*A → t ≤ Y →
          ∀ (p : UnitTorus × UnitTorus) (y : UnitTorus) (U : Set UnitTorus),
          U ⊆ Metric.closedBall y (Real.exp t/A^20) →
          Cloud.SmallConclusion ν₀ (rawInfo W U).space
            {z | A^(-1/8:ℝ) < entrySizeRatio (h.contact hj ht) p (Real.exp t) z} A N Q := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨_,_,make⟩ := Alarm.Selection.make hβ hu W φ hT
  have hH : 1 ≤ max 0 Q + 3 := by have := le_max_left 0 Q; linarith
  let d : Spatial.Deep.Depth := ⟨max 0 Q + 3,hH⟩
  have hd := Spatial.Deep.depth_pos d
  have hd' := Spatial.Deep.depth_pos (Spatial.Deep.bump d)
  have hc' : 0 < ratioConst+1 := by linarith only [ratio_const_nonneg]
  filter_upwards [Gauge.exists_large (β:=β) W φ,Alarm.OffBall.clipping W φ hd.le,
    Alarm.OffBall.clipping W φ (show 0 ≤ 64*d.val by positivity),
    Alarm.OffBall.clipping W φ (show 0 ≤ 64*(Spatial.Deep.bump d).val by positivity),
    eventually_gt_atTop (0:ℝ)] with B hg hp hk hh' hb
  obtain ⟨q,m,hs,hδ,⟨b⟩,hh,_,_,_⟩ := make B hb
  refine ⟨q,m,hg q m hs,?_⟩
  have hpw := (power_inputs W φ m hb b (ζ₀:=d) hh' hT hh hδ hu).2
  have hsC := Spatial.Deep.all_scarce (ζ₀:=d) W φ m 2 (by norm_num) b hh hb hk hδ hu hT
  obtain ⟨l,hsc,hin,hscarce,hturn⟩ := (hpw.and
    ((all_inward W φ m 2 (by norm_num) b hh hb hδ hu hT).and
      (hsC.and (turn_cold_data W φ m hb b hT)))).exists
  filter_upwards [prefix_raw_crop W φ m hb b hd.le hp hT hh hδ hu,hin] with R hr hr₂
  filter_upwards [hr,hr₂,eventually_ge_atTop (0:ℝ)] with J hj hJ hJ'
  obtain ⟨κ,hκ,ho⟩ := hj
  obtain ⟨D,hD,hcol⟩ := prefix_columnsRatio (hscarce J) q.short
  obtain ⟨e,he,hctrl,_⟩ := hturn J
  obtain ⟨C,hC,hc⟩ := prefix_total hctrl he b.moving b.profiles
  filter_upwards [ho,hcol,hc,entry_localRatio_all (W:=W) (φ:=φ) (m:=m) (B:=B) N Q hC.le hD hκ,
    hJ,prefix_arc16 (hsc J) zero_lt_one hc',
    prefix_microRatio (W:=W) (φ:=φ) (m:=m) (B:=B) N Q hκ,
    entry_priceRatio (β:=β) (μ:=ν₀) ⌈N⌉₊ hC.le,
    prefix_earliest W φ m B ⌈N⌉₊ hJ',eventually_ge_atTop thermalSpan,
    late_terminal (W:=W) (φ:=φ) (m:=m) (B:=B) hu,
    Cloud.eventual_product hκ N Q,eventually_ge_atTop (1/κ),eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((1024/β)^2)] with A hcrop ha h₁ h₂ hi hbase h₃ h₄ h₅ hspan hlate hprod his hone hlarge
  intro s x Y hx hf
  have hm : ‖kinetic x‖ ≤ β/1024 := by
    refine hx.small.trans ?_
    have he := (Real.le_sqrt (by positivity : 0 ≤ 1024/β) s.pos.le).mpr hlarge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr s.pos),div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    linarith only [(div_le_iff₀ hβ).mp he]
  let h := s.room_end hx.toInside hm
  refine ⟨h,?_,?_⟩
  · intro j hj hy i y U hU
    have hu : U ⊆ Metric.closedBall y (κ*Real.sqrt (s.grid.t (j+1))) := by
      refine hU.trans (Metric.closedBall_subset_closedBall ?_)
      have hA := s.pos
      have hp : (1:ℝ) ≤ κ * A^20 := by
        rw [mul_comm]
        exact (div_le_iff₀ hκ).mp (his.trans (le_self_pow₀ hone (by decide)))
      rw [div_le_iff₀ (by positivity)]
      simpa only [one_mul,mul_right_comm κ (A^20)] using
        mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg (s.grid.t (j+1)))
    have he : MeasurableSet (h.alarmCell j i) := m.readMask_meas W φ h.data.i s.grid B
      h.data.c h.data.kinetic h.symbol s.rolling_good.2.1.1 j i
    refine hprod (rawInfo W U).le he ?_
    intro F hF
    rw [h.alarmCell_eq]
    exact (hcrop h hx hf j hj hy i y F (rawInfo_mono hu _ hF)).trans
      (add_le_add le_rfl (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (by change -(max 0 Q + 3) ≤ -(max 0 Q + 2); linarith) s.pos.le)))
  intro j t hj ht' ht₂ hy
  have hft : Through (s.sample x) P t R :=
    fun i hi z hz hu => hf i hi z hz (hu.trans hy)
  have hlocal := hcrop h hx hft
  have ht₀ := ht₂.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) s.pos.le)
  by_cases hτ : thermalSpan*s.startTime ≤ Real.exp t^2
  case neg =>
    have hv := s.valid hx
    have hu := hi _ (s.at_length x) hv
    have hw := hbase h hj ht' ht₂ hv hu hft
    have hh : thermalSpan ≤ A^28 := hspan.trans (le_self_pow₀ (thermalSpan_ge.trans hspan) (by decide))
    have hc := (le_of_not_ge hτ).trans (mul_le_mul_of_nonneg_right hh s.startTime_pos.le)
    have hj₂ := early_slot (s:=s) hj ht' hc (hlate (s:=s))
    exact h₃ h hj₂ ht' ht₀ hc hlocal hw (h₅ h hx hu hj₂ ht' hft (le_of_not_ge hτ))
  have hs : s.grid.logPoint 0 ≤ t-Real.log thermalSpan/2 := by
    have hu : s.startTime ≤ Real.exp (t-Real.log thermalSpan/2)^2 := by
      change s.startTime ≤ radiusTime (t-Real.log thermalSpan/2)
      rw [peel_ratio,le_div_iff₀' thermalSpan_pos]
      exact hτ
    rw [Mesh.logPoint,Nat.zero_min,s.grid.start]
    exact (Real.log_le_iff_le_exp (Real.sqrt_pos.mpr s.startTime_pos)).mpr
      (Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hu⟩)
  have hi' := hi _ (s.at_length x) (s.valid hx)
  have hprice := h₁ h hx hi' hj ht' ht₂ hft hs

  by_cases hh : A^28*s.startTime ≤ Real.exp t^2
  · exact h₂ h hj ht' ht₀ hh (fun l hl _ => hlocal l (hl.trans_le hj)
        ((s.grid.logPoint_mono (Nat.succ_le_of_lt hl)).trans ht'.1))
      (ha h hj ht' ht₂ (s.valid hx) hi' hft) hprice
  have hv := s.valid hx
  have hw := hbase h hj ht' ht₂ hv (hi _ (s.at_length x) hv) hft
  have hj₂ := early_slot (s:=s) hj ht' (le_of_not_ge hh) (hlate (s:=s))
  refine h₃ h hj₂ ht' ht₀ (le_of_not_ge hh) hlocal hw ?_
  exact fun p => h₄ (Real.exp_pos _) (h.contact hj ht') p (hprice p)

end Critical.Shield.Method.Vary.Gauge.Room
end
