import PaperAlignment.PowerPeakBoth
import PaperAlignment.PowerPeakPanel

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

/-- A common physical sample, method and exceptional set for scheduled events
on both sides of every insertion and for a prescribed family of auxiliary lists. -/
theorem T_clusters_counts (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) (Q:ℝ) (L:ℕ)
    {D d σ₀ : ℝ} (hD : 0 < D) (hd : 0 < d) (hσ : 0 < σ₀) (hlim : σ₀ < 1/32) :
    letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      q.δ ≤ β ∧ 103 < m.H ∧ Nonempty (Alarm.Family m) ∧
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ (H H₁ : ℕ) (K C c : ℝ), 0 < H ∧ 0 < K ∧ 0 < C ∧ 0 < c ∧
      ∀ D₁ D₂ : ℝ, 0 ≤ D₁ → ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body),
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        ∃ h : s.Room (-A,x,0),
        ∀ l : ℕ, (l:ℝ) ≤ Real.exp A →
          ∀ (size : Fin l → ℕ) (U : ∀ i, Table s (Fin (size i))),
          (∀ i, (size i:ℝ) ≤ A^D₂) → (∀ i, ThinTable (U i).time Finset.univ L) →
          ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 5*Real.exp (-Q*A) ∧
          ∀ z ∉ E, Tally s.grid (h.doubleAlerts D d) H D₁ K C c z ∧
          ∀ i : Fin l, ∀ p : UnitTorus,
            (Finset.univ.filter (fun a => z ∈ (U i).meet h p D d a)).card ≤ H₁ := by
  letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨_,_,make⟩ := Alarm.Selection.make hβ hu W φ hT
  let ζ₀ : Depth := ⟨max 0 Q + 10,by linarith only [le_max_left 0 Q]⟩
  let ζ₁ : Depth := ⟨max 0 Q + 11,by linarith only [le_max_left 0 Q]⟩
  have hz : 0 ≤ 64*ζ₀.val := mul_nonneg (by norm_num) (depth_pos ζ₀).le
  have hz' : 0 ≤ 64*ζ₁.val := mul_nonneg (by norm_num) (depth_pos ζ₁).le
  filter_upwards [Gauge.exists_large (β:=β) W φ,Alarm.OffBall.clipping W φ hz,
    Alarm.OffBall.clipping W φ hz',eventually_gt_atTop (0:ℝ),all_mask_grid W φ hu (le_max_left 0 Q)]
    with B hg hp hp₁ hb hmask
  obtain ⟨q,m,hs,hδ,⟨b⟩,hh,_,_,_⟩ := make B hb
  refine ⟨q,m,hδ,hh,⟨b⟩,hg q m hs,?_⟩
  obtain ⟨Λ,hΛ,hcov⟩ := double_cover W φ q B hD hd
  filter_upwards [at_scheduled W φ m hb b (ζ₀:=ζ₀) hp hh hδ hu hD (half_pos hd),hmask q m b hh hδ,
    localized_panel W φ m hb b (ζ₀:=ζ₁) hp₁ hh hδ hu (by positivity : 0 < D+1) hd]
    with R hr hr' hR
  filter_upwards [hr,hr',hR] with J hj hj' hJ
  obtain ⟨M,κ,c,hM,hκ,hc,hcβ,ho⟩ := hj
  obtain ⟨H,K,C,hH,hK,hC,hcount⟩ := grid_counts W q.setup (le_max_left 0 Q) hM hκ hc hcβ
  obtain ⟨H',K',C',hH',hK',hC',hcount'⟩ := hj'
  obtain ⟨M₁,κ₁,hκ₁,ho₁⟩ := hJ
  obtain ⟨K₁,n,hn,hK₁⟩ := rare_table (W:=W) hκ₁ M₁ ζ₁.val
  let C₁ := K₁*((n+1)*L)
  refine ⟨H+H',C₁+L,(K+K')*(2*Λ+1)^4,(C+C')*(Λ+1)^4*(2*Λ+1)^4,
    min (c/2) (β/2),by omega,by positivity,by positivity,lt_min (half_pos hc) (half_pos hβ),?_⟩
  intro D₁ D₂ hD₁
  filter_upwards [ho,hcount (D₁+1),hcount' (D₁+1),eventually_ge_atTop ((1024/β)^2),
      ho₁,hK₁ D₂,Board.Micro.tau_lower W B,eventually_ge_atTop (Λ+4),eventually_ge_atTop (2*Real.pi/β)]
    with A hlocal hgrid hmask' hlarge hlocal₁ hrare hτ hA hπ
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
  obtain ⟨E,hE,hp',hh⟩ := tally_transfer (r:=s.grid) (J:=H) (d:=D₁+1) (K:=K) (C:=C)
    (c:=c/2) (H:=max 0 Q) (P:=P) hv he
  obtain ⟨F,hF,hq,hl⟩ := hmask' h hx hf
  intro l hl' size U hsz ht
  let F₁ (i : Fin l) := (U i).excess h D d (C₁+L)
  have he₁ (i : Fin l) : (ν₀).real (F₁ i) ≤ Real.exp (-(ζ₁.val-10)*A) := by
    refine collect_net A ζ₁.val s.pos.le (ν₀) ?_ ((U i).thick_net h (ht i) (hτ s))
    intro p
    obtain ⟨V,hV,hbound⟩ := hlocal₁ h hx hf (U i) p
    exact hrare hV (ht i) (by rw [Finset.card_univ,Fintype.card_fin];exact hsz i) hbound
  let V := ⋃ i, F₁ i
  have hv : (ν₀).real V ≤ Real.exp (-Q*A) := by
    refine (measureReal_iUnion_fintype_le F₁).trans ((Finset.sum_le_sum (fun i _ => he₁ i)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hl' (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    change A + -(max 0 Q+11-10)*A ≤ -Q*A
    linarith only [mul_le_mul_of_nonneg_right (le_max_right 0 Q) s.pos.le]
  let T := E ∪ F ∪ V
  refine ⟨toMeasurable (ν₀) T,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [measureReal_def,measure_toMeasurable]
    change (ν₀).real (E ∪ F ∪ V) ≤ _
    have hs : Real.exp (-(max 0 Q)*A) ≤ Real.exp (-Q*A) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_right _ _)) s.pos.le)
    exact (measureReal_union_le _ _).trans ((add_le_add
      ((measureReal_union_le _ _).trans (add_le_add hp' hq)) hv).trans (by linarith only [hs]))
  intro z hz
  have hn := not_or.mp (show ¬(z ∈ E ∪ F ∨ z ∈ V) from
    fun h => hz (subset_toMeasurable _ T h))
  have hn' := not_or.mp (show ¬(z ∈ E ∨ z ∈ F) from hn.1)
  have ht := Tally.union s.pos.le hC.le hC'.le (hh _ hn'.1) (hl _ hn'.2)
  refine ⟨NearCell.tally hD₁ (hcov hπ h z) hΛ hA (add_pos hC hC').le ht,?_⟩
  intro i p
  exact le_of_not_gt fun h' => hn.2 (Set.mem_iUnion.mpr ⟨i,p,h'⟩)
end Critical.Shield.Method.Vary.Gauge.Room
end
