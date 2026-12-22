import PaperAlignment.PowerSmallLocal
import PaperAlignment.PowerSmallMask

/-! The physical instance of T:small for a deterministic observation in the long part of
the prefix. The mesh lower cutoff is quantitative, and no restart schedule is needed. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem T_small_kernel (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) (N Q:ℝ) :
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body),
        Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
        ∃ h : s.Room (-A,x,0),
        ∀ {j : ℕ} {t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
          -A ≤ t → t < -β*A → A^28*s.startTime ≤ (Real.exp t)^2 →
          ∀ (p : UnitTorus × UnitTorus) (y : UnitTorus) (U : Set UnitTorus),
          U ⊆ Metric.closedBall y (Real.exp t/A^20) →
          Cloud.SmallConclusion ν₀ (rawInfo W U).space
            {z | A^(-1/8:ℝ) < entrySize (h.contact hj ht) p (Real.exp t) z} A N Q := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨_,_,make⟩ := Alarm.Selection.make hβ hu W φ hT
  have hH : 1 ≤ max 0 Q + 3 := by have := le_max_left 0 Q; linarith
  let d : Spatial.Deep.Depth := ⟨max 0 Q + 3,hH⟩
  have hd := Spatial.Deep.depth_pos d
  filter_upwards [Gauge.exists_large (β:=β) W φ,Alarm.OffBall.clipping W φ hd.le,
    Alarm.OffBall.clipping W φ (show 0 ≤ 64*d.val by positivity),
    eventually_gt_atTop (0:ℝ)] with B hg hp hk hb
  obtain ⟨q,m,hs,hδ,⟨b⟩,hh,_,_,_⟩ := make B hb
  refine ⟨q,m,hg q m hs,?_⟩
  have ht := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually (crop_rolling W φ m hb b hd.le hp hT hh hδ hu),
    ht.eventually (physical_columns W φ m hb b (ζ₀:=d) hk hT hh hδ hu),
    eventually_gt_atTop (0:ℝ)] with R hr hr₁ hR
  filter_upwards [hr,ht.eventually hr₁,ht.eventually
    (turn_cold W φ m hb b hT hh hδ hu (show 0 < 2*R by positivity))] with J hj hj₁ hj₂
  obtain ⟨κ,hκ,ho⟩ := hj
  obtain ⟨D,hD,hcol⟩ := hj₁
  obtain ⟨C,hC,hc⟩ := hj₂
  filter_upwards [ho,hcol,hc,entry_local (W:=W) (φ:=φ) (m:=m) (B:=B) N Q hC.le hD hκ,
    eventually_ge_atTop ((1024/β)^2)] with A hcrop ha h₁ h₂ hlarge
  intro s x hx hf
  have hm : ‖kinetic x‖ ≤ β/1024 := by
    refine hx.small.trans ?_
    have he := (Real.le_sqrt (by positivity : 0 ≤ 1024/β) s.pos.le).mpr hlarge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr s.pos),div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    linarith only [(div_le_iff₀ hβ).mp he]
  let h := s.room_end hx.toInside hm
  refine ⟨h,?_⟩
  have hstop : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  have he₀ := (s.grid.logPoint_mono (Nat.zero_le s.grid.k)).trans_eq hstop
  have hq := s.grid.first_spec he₀ hstop.ge
  have p' : s.Shot (-β*A) := ⟨hq.1,hq.2⟩
  have hP : (-A,x,0) ∈ Plate β J A := by
    change A ≤ - -A ∧ - -A ≤ (⌊A⌋₊:ℝ)+1 ∧ Trajectory.Body.Safe β (2*J) (- -A) x
    rw [neg_neg]
    exact ⟨le_rfl,(Nat.lt_floor_add_one A).le,hx⟩
  specialize hcrop s (w:=(-A,x,0)) p'
  rw [show -(-A,x,(0:Trajectory.Body)).1 = A from neg_neg A] at hcrop
  have hc := hcrop s h hP rfl le_rfl (FlatBoard.terminal_duty hf)
  intro j t hj ht' ht₁ ht₂ hτ
  have hj₁ : j ≤ s.grid.firstFace (-β*A) := by
    by_contra! h
    exact (not_le.mpr ht₂) ((p'.arc.2.trans (s.grid.logPoint_mono h)).trans ht'.1)
  have hj₂ : j < s.grid.k := lt_of_le_of_ne hj (fun he =>
    (not_le.mpr ht₂) (hstop.ge.trans (he ▸ ht'.1)))
  have hv : Through (s.rolling (-(-A,x,(0:Trajectory.Body)).1) x) P t (2*R) := by
    change Through (s.rolling (- -A) x) P _ _
    rw [neg_neg]
    apply (s.through s x le_rfl rfl ht₂).mpr
    exact fun j hj t h ht => hf j hj t h (ht.trans ht₂.le)
  obtain ⟨E,hE,he,hgood⟩ := ha h (show Gauge W φ m B (- -A) by rw [neg_neg]; exact s) hj ht'
    (by simp) (by simp) (by change _ < -β*(- -A); rwa [neg_neg])
    (by change Trajectory.Body.Safe β (2*J) (- -A) x; rwa [neg_neg]) hv
  have ht₀ := ht₂.le.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) s.pos.le)
  refine h₂ h hj₂ ht' ht₀ hτ (fun l hl => hc l (hl.trans_le hj₁)) ⟨E,hE,?_,hgood⟩ ?_
  · simpa only [neg_neg] using he
  exact h₁ h hx hf hj₂ ht' ht₁ ht₂ _ (Nat.mul_pos (by decide : 0 < 2) (Green.orderAt_pos s.pos))

end Critical.Shield.Method.Vary.Gauge.Room
