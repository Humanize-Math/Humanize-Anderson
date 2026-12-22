import PaperAlignment.PowerPeakMaskCount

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
open MeanPath Alarm.OffBall Spatial Spatial.PulsePeak Shot Classical
open Spatial.Deep (Depth depth_pos)

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

/-- The scheduled cells are tested for the actual incoming smoothed kernel
and for the actual physical mask together. One exceptional event covers
all centers, all reference radii and all scheduled layers. -/
theorem T_clusters_scheduled_joint (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) (Q:ℝ)
    {D d σ₀ : ℝ} (hD : 0 < D) (hd : 0 < d) (hσ : 0 < σ₀) (hlim : σ₀ < 1/32) :
    letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ (H : ℕ) (K C c : ℝ), 0 < H ∧ 0 < K ∧ 0 < C ∧ 0 < c ∧
      ∀ D₁ : ℝ, ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body),
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        ∃ h : s.Room (-A,x,0),
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 4*Real.exp (-Q*A) ∧
          ∀ z ∉ E, Tally s.grid (fun j i => h.heatAlerts D d j i ∪ h.alarmCell j i) H D₁ K C c z := by
  letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨_,_,make⟩ := Alarm.Selection.make hβ hu W φ hT
  let ζ₀ : Depth := ⟨max 0 Q + 10,by linarith only [le_max_left 0 Q]⟩
  have hz : 0 ≤ 64*ζ₀.val := mul_nonneg (by norm_num) (depth_pos ζ₀).le
  filter_upwards [Gauge.exists_large (β:=β) W φ,Alarm.OffBall.clipping W φ hz,
    eventually_gt_atTop (0:ℝ),all_mask_grid W φ hu (le_max_left 0 Q)] with B hg hp hb hmask
  obtain ⟨q,m,hs,hδ,⟨b⟩,hh,_,_,_⟩ := make B hb
  refine ⟨q,m,hg q m hs,?_⟩
  filter_upwards [at_scheduled W φ m hb b (ζ₀:=ζ₀) hp hh hδ hu hD hd,hmask q m b hh hδ] with R hr hr'
  filter_upwards [hr,hr'] with J hj hj'
  obtain ⟨M,κ,c,hM,hκ,hc,hcβ,ho⟩ := hj
  obtain ⟨H,K,C,hH,hK,hC,hcount⟩ := grid_counts W q.setup (le_max_left 0 Q) hM hκ hc hcβ
  obtain ⟨H',K',C',hH',hK',hC',hcount'⟩ := hj'
  refine ⟨H+H',K+K',C+C',min (c/2) (β/2),by omega,by positivity,by positivity,
    lt_min (half_pos hc) (half_pos hβ),?_⟩
  intro D₁
  filter_upwards [ho,hcount D₁,hcount' D₁,eventually_ge_atTop ((1024/β)^2)] with A hlocal hgrid hmask' hlarge
  intro s x hx hf
  have hm : ‖kinetic x‖ ≤ β/1024 := by
    refine hx.small.trans ?_
    have he := (Real.le_sqrt (by positivity : 0 ≤ 1024/β) s.pos.le).mpr hlarge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr s.pos),div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    linarith only [(div_le_iff₀ hβ).mp he]
  let h := s.room_end hx.toInside hm
  refine ⟨h,?_⟩
  obtain ⟨Y,hY,he⟩ := hlocal h hx hf
  have hp (j) (hj : j < s.grid.k) : ((s.grid.tiles j).n:ℝ) ≤ Real.exp (5*A) := by
    have hu' := cell_count s.grid j hj (by norm_num : (0:ℝ) ≤ 2+1) hb
      (record_length s.pos 0).ge s.pos.le (s.start 0).offset q.setup.short
    rwa [record_length] at hu'
  have hv := hgrid s.grid Y hp hY
  obtain ⟨E,hE,hp',hh⟩ := tally_transfer (r:=s.grid) (J:=H) (d:=D₁) (K:=K) (C:=C)
    (c:=c/2) (H:=max 0 Q) (P:=P) hv he
  obtain ⟨F,hF,hq,hl⟩ := hmask' h hx hf
  refine ⟨E ∪ F,hE.union hF,?_,?_⟩
  · have hs : Real.exp (-(max 0 Q)*A) ≤ Real.exp (-Q*A) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_right _ _)) s.pos.le)
    exact (measureReal_union_le E F).trans ((add_le_add hp' hq).trans (by linarith only [hs]))
  intro z hz
  have hn := not_or.mp (show ¬(z ∈ E ∨ z ∈ F) from hz)
  exact Tally.union s.pos.le hC.le hC'.le (hh _ hn.1) (hl _ hn.2)
end Critical.Shield.Method.Vary.Gauge.Room
end
