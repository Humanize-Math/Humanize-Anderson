import PaperAlignment.PowerPeakConditional

noncomputable section
namespace Critical.Shield.Spatial.PulsePeak
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
open Alarm.OffBall Method Method.Cloud Metric Classical
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable {I : Type} [DecidableEq I] {β τ A D d H M κ c : ℝ} {s : Setup β}
  {r : Mesh s A τ} {E : I → Set (ℕ → Ω)} {x : I → UnitTorus} {R : I → ℝ}

variable {Y F : ∀ j, Fin (r.tiles j).n → Set (ℕ → Ω)} {J : ℕ} {K C : ℝ} 


theorem Tally.reduce (hn : 1 ≤ A) (hd : d ≤ D) {z : ℕ → Ω}
    (h : Tally r Y J D K C c z) : Tally r Y J d K C c z := by
  refine ⟨?_,?_,h.2.2⟩
  · intro x
    obtain ⟨t,ht,ht'⟩ := h.1 x
    refine ⟨t,ht,?_⟩
    intro j hj i hx hz
    refine ht' j hj i (hx.trans ?_) hz
    exact mul_le_mul_of_nonneg_right (sub_le_sub (pow_le_pow_right₀ hn
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.ceil_mono hd)) 2)) le_rfl) (Real.sqrt_nonneg _)
  intro x b hb
  have hh : A^d ≤ A^D := Real.rpow_le_rpow_of_exponent_le hn hd
  have hn' := zero_lt_one.trans_le hn
  have h₀ := div_le_div_of_nonneg_left hb.le (Real.rpow_pos_of_pos hn' d) hh
  have h₁ := mul_le_mul_of_nonneg_right hh hb.le
  let I := (Finset.range r.k).filter (fun j =>
    b/(A^D) ≤ Real.sqrt (r.t (j+1)) ∧ Real.sqrt (r.t (j+1)) ≤ A^D*b)
  have hsub : (Finset.range r.k).filter (fun j =>
      b/(A^d) ≤ Real.sqrt (r.t (j+1)) ∧ Real.sqrt (r.t (j+1)) ≤ A^d*b) ⊆ I := by
    intro j hj
    obtain ⟨hj,hl,hu⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hj,h₀.trans hl,hu.trans h₁⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans
    ((Finset.sum_le_sum ?_).trans (h.2.1 x b hb))
  intro j _
  apply Nat.cast_le.mpr
  refine Finset.card_le_card fun i hi => ?_
  obtain ⟨hl,ha⟩ := ((r.tiles j).litNear_iff _ _ _ _).mp hi
  exact ((r.tiles j).litNear_iff _ _ _ _).mpr ⟨hl.trans_le
    (by linarith only [h₁]),ha⟩

end Critical.Shield.Spatial.PulsePeak
end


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

/-- Manuscript T:clusters. The raw conditional estimate and all three cell
counts hold for the same method and sample, up to both faces of the last insertion. -/
theorem T_clusters (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) (N Q:ℝ) (L:ℕ)
    {D d σ₀ : ℝ} (hD : 0 < D) (hd : 0 < d) (hσ : 0 < σ₀) (hlim : σ₀ < 1/32) :
    letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      q.δ ≤ β ∧ 103 < m.H ∧ Nonempty (Alarm.Family m) ∧
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ (H H₁ : ℕ) (K C c κ : ℝ), 0 < κ ∧ 0 < H ∧ 0 < K ∧ 0 < C ∧ 0 < c ∧
      ∀ D₁ D₂ : ℝ, ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body),
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        ∃ h : s.Room (-A,x,0),
        ConditionalCells h κ N Q D d ∧
        ∀ l : ℕ, (l:ℝ) ≤ Real.exp A →
          ∀ (size : Fin l → ℕ) (U : ∀ i, Table s (Fin (size i))),
          (∀ i, (size i:ℝ) ≤ A^D₂) → (∀ i, ThinTable (U i).time Finset.univ L) →
          ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 5*Real.exp (-Q*A) ∧
          ∀ z ∉ E, Tally s.grid (h.doubleAlerts D d) H D₁ K C c z ∧
          ∀ i : Fin l, ∀ p : UnitTorus,
            (Finset.univ.filter (fun a => z ∈ (U i).meet h p D d a)).card ≤ H₁ := by
  letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
  filter_upwards [T_clusters_counts W φ β hβ hu Q L hD hd hσ hlim,
    conditional_cells W φ hβ hu N Q hD hd] with B hb hc
  obtain ⟨q,m,hδ,hh,⟨b⟩,hg,ho⟩ := hb
  refine ⟨q,m,hδ,hh,⟨b⟩,hg,?_⟩
  filter_upwards [ho,hc q m hδ hh b] with R hr hr'
  filter_upwards [hr,hr'] with J hj hj'
  obtain ⟨H,H₁,K,C,c,hH,hK,hC,hc,hcount⟩ := hj
  obtain ⟨κ,hκ,hcost⟩ := hj'
  refine ⟨H,H₁,K,C,c,κ,hκ,hH,hK,hC,hc,?_⟩
  intro D₁ D₂
  filter_upwards [hcount (max 0 D₁) D₂ (le_max_left _ _),hcost,eventually_ge_atTop (1:ℝ)]
    with A ha ha' hA s x hx hf
  obtain ⟨h,hh⟩ := ha s x hx hf
  refine ⟨h,ha' h hx hf,?_⟩
  intro l hl size U hsz ht
  obtain ⟨E,hE,hp,he⟩ := hh l hl size U hsz ht
  exact ⟨E,hE,hp,fun z hz => ⟨Tally.reduce hA (le_max_right _ _) (he z hz).1,(he z hz).2⟩⟩
end Critical.Shield.Method.Vary.Gauge.Room
end
