import PaperAlignment.PowerMicroEarliest
import PaperAlignment.PowerMicroTheorem

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance microRatioPrefixInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem T_small_kernel_prefix (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) (N Q:ℝ) :
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body),
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        ∃ h : s.Room (-A,x,0),
        ∀ {j : ℕ} {t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
          t < -β*A →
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
  obtain ⟨l,hsc,hin⟩ := (hpw.and
    (all_inward W φ m 2 (by norm_num) b hh hb hδ hu hT)).exists
  filter_upwards [all_raw_crop W φ m hb b hd.le hp hT hh hδ hu,
    physical_columnsRatio W φ m hb b (ζ₀:=d) hk hT hh hδ hu,hin,
    eventually_gt_atTop (0:ℝ)] with R hr hr₁ hr₂ hR
  filter_upwards [hr,hr₁,turn_ratio W φ m hb b hT hh hδ hu hR,hr₂,eventually_ge_atTop (0:ℝ)] with J hj hj₁ hj₂ hJ hJ'
  obtain ⟨κ,hκ,ho⟩ := hj
  obtain ⟨D,hD,hcol⟩ := hj₁
  obtain ⟨C,hC,hc⟩ := hj₂
  filter_upwards [ho,hcol,hc,entry_localRatio (W:=W) (φ:=φ) (m:=m) (B:=B) N Q hC.le hD hκ,
    hJ,base_arc16 (hsc J) zero_lt_one hc',
    entry_microRatio (W:=W) (φ:=φ) (m:=m) (B:=B) N Q hκ,
    entry_priceRatio (β:=β) (μ:=ν₀) ⌈N⌉₊ hC.le,
    earliest W φ m B ⌈N⌉₊ hJ',eventually_ge_atTop thermalSpan,
    eventually_ge_atTop ((1024/β)^2)] with A hcrop ha h₁ h₂ hi hbase h₃ h₄ h₅ hspan hlarge
  intro s x hx hf
  have hm : ‖kinetic x‖ ≤ β/1024 := by
    refine hx.small.trans ?_
    have he := (Real.le_sqrt (by positivity : 0 ≤ 1024/β) s.pos.le).mpr hlarge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr s.pos),div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    linarith only [(div_le_iff₀ hβ).mp he]
  let h := s.room_end hx.toInside hm
  refine ⟨h,?_⟩
  have hstop : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  intro j t hj ht' ht₂
  have hj₂ : j < s.grid.k := lt_of_le_of_ne hj (fun he =>
    (not_le.mpr ht₂) (hstop.ge.trans (he ▸ ht'.1)))
  have ht₀ := ht₂.le.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) s.pos.le)
  by_cases hτ : thermalSpan*s.startTime ≤ Real.exp t^2
  case neg =>
    have hv := s.valid hx
    have hu := hi _ (s.at_length x) hv
    have hw := hbase h hj ht' ht₂.le hv hu hf
    have hh : thermalSpan ≤ A^28 := hspan.trans (le_self_pow₀ (thermalSpan_ge.trans hspan) (by decide))
    have hc := (le_of_not_ge hτ).trans (mul_le_mul_of_nonneg_right hh s.startTime_pos.le)
    exact h₃ h hj₂ ht' ht₀ hc (hcrop h hx hf) hw (h₅ h hx hu hf hj₂ ht' (le_of_not_ge hτ))
  have hs : s.grid.logPoint 0 ≤ t-Real.log thermalSpan/2 := by
    have hu : s.startTime ≤ Real.exp (t-Real.log thermalSpan/2)^2 := by
      change s.startTime ≤ radiusTime (t-Real.log thermalSpan/2)
      rw [peel_ratio,le_div_iff₀' thermalSpan_pos]
      exact hτ
    rw [Mesh.logPoint,Nat.zero_min,s.grid.start]
    exact (Real.log_le_iff_le_exp (Real.sqrt_pos.mpr s.startTime_pos)).mpr
      (Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hu⟩)
  have hprice := h₁ h hx hf hj₂ ht' hs ht₂ _ (Nat.mul_pos (by decide : 0 < 2) (Green.orderAt_pos s.pos))

  have hc := hcrop h hx hf
  by_cases hh : A^28*s.startTime ≤ Real.exp t^2
  · have hv : Through (s.rolling (-(-A,x,(0:Trajectory.Body)).1) x) P t R := by
      change Through (s.rolling (- -A) x) P _ _
      rw [neg_neg]
      apply (s.through s x le_rfl rfl ht₂).mpr
      exact fun j hj t h ht => hf j hj t h (ht.trans ht₂.le)
    obtain ⟨E,hE,he,hgood⟩ := ha h (show Gauge W φ m B (- -A) by rw [neg_neg]; exact s) hj ht'
      (by simp) (by simp) (by change _ < -β*(- -A); rwa [neg_neg])
      (by change Trajectory.Body.Safe β J (- -A) x; rwa [neg_neg]) hv
    refine h₂ h hj₂ ht' ht₀ hh (fun l hl _ => hc l (hl.trans hj₂)) ⟨E,hE,?_,hgood⟩ hprice
    simpa only [neg_neg] using he
  have hv := s.valid hx
  have hw := hbase h hj ht' ht₂.le hv (hi _ (s.at_length x) hv) hf
  refine h₃ h hj₂ ht' ht₀ (le_of_not_ge hh) hc hw ?_
  exact fun p => h₄ (Real.exp_pos _) (h.contact hj ht') p (hprice p)

end Critical.Shield.Method.Vary.Gauge.Room
end
