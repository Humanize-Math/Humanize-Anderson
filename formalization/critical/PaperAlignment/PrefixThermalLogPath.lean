import PaperAlignment.PrefixThermalPath
import PaperAlignment.PrefixThermalLogSlots
import PaperAlignment.PrefixLogPath

/-! The time derivative of the third cumulant has integrated size
bounded by a logarithmic factor times the fourth power of the coupling. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance shortThirdLogFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {n i j : ℕ} {a b c d x y u e K H z₁ γ : ℝ}
local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length

variable [ζ₀ : PrefixWidth] {r : Track v}


open Force Force.Mean Force.Mean.PairPath

private theorem sum_log_bound_σ (F : Fin n → ℂ) {A : ℝ} (h : ∀ i, ‖F i‖ ≤ A) :
    ‖∑ i, F i‖ ≤ n*A := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (s := Finset.univ)
    fun i _ => h i).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]


theorem log_costs_σ {D K A κ γ M : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hg : 0 < γ)
    (m : Method q.setup) (P : ProbabilityMeasure Ω) :
    ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      v.p.i.length = l → ∀ y, r.SlotPrices_σ 3 D K A κ γ y → r.LogSlots_σ 3 M y →
      r.Speed_σ tripleOrder y (LogBound.budget l 1024) := by
  have hT := mul_nonneg (cumulantWeightSum_nonneg (Fin 3)) hM
  filter_upwards [LogBound.weighted_log (mul_nonneg (Nat.cast_nonneg 3) hA)
    (mul_nonneg (Nat.cast_nonneg 3) hT) hg (by decide : 0 < 3)
    (by decide) (le_refl 20) (by decide : 1024 ≤ 2048)] with l hl
  intro s v r he y h h' j hj x hx hxy
  subst l
  obtain ⟨hs,hd⟩ := h' j hj x hx hxy
  refine hl (x:=x) (C:=generator_σ (law P : Measure (Space Ω))
    (r.field j x) (r.velocity j x) x) ?_ ?_ tripleOrder
  · intro z p q
    exact (sum_log_bound_σ _ (fun i => h.flux j hj x hx i z p q)).trans_eq (by ring)
  · intro z
    refine (sum_log_bound_σ _ (fun i => hs.production hd i z)).trans_eq ?_
    rw [← LogBound.entry_four,show (3:ℕ)-1=2 from rfl]
    ring

theorem log_path_σ (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles)
    {f : ℝ} (hf : 0 < f) (ht : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      v.p.Origin W φ L B → v.p.i.length = l → ∀ y, r.logRadius r.k ≤ y → r.Peel_σ f z₁ K c y →
      r.Speed_σ tripleOrder y (LogBound.budget l 1024) ∧ r.Steps_σ tripleOrder (tiny l^1800) := by
  obtain ⟨K,N₀,hK,hs⟩ := peel_window_σ (L := L) (B := B) W φ m hf hc
  obtain ⟨D,C,A,κ,γ,hD,hC,hA,hκ,hγ,h⟩ :=
    slot_prices_σ W φ m L B hm ht (half_pos hc) (by decide : 0 < 3) (by decide)
  obtain ⟨M,hM,hu'⟩ := log_prices_σ W φ m L B hm ht (half_pos hc) (by decide : 0 < 3) (by decide)
  refine ⟨K,hK,?_⟩
  filter_upwards [h,hu',eventually_ge_atTop N₀,Visit.Retained.log_admissible hf,
    LogBound.accommodates f,log_costs_σ (D:=D) (K:=C) (κ:=κ) hM hA hγ m P,
    path_costs_σ hC hD hA hκ hγ m P (by decide : 2 ≤ 3) (by decide)
      (by decide : 1018+2 ≤ 255*(3+1)) tripleOrder] with l hh h₁ hn ho hl h₂ h₃
  intro s v r h₀ he y hy hp
  subst l
  have hw := hh r h₀ rfl y (fun j hj x hx hxy u z hz =>
    hs h₀ hn r j hj x hx hu (hp j hj x hx hxy) u z ⟨ho.trans hz.1,hz.2⟩)
  have hw' := h₁ r h₀ rfl y (fun j hj x hx hxy u z hz =>
    hs h₀ hn r j hj x hx hu (hp j hj x hx hxy) u z ⟨hl.trans hz.1,hz.2⟩)
  exact ⟨h₂ r rfl y hw hw',(h₃ r rfl y hy hw).2⟩

end Critical.Shield.Alarm.OffBall.Source.Scan.Track
