import PaperAlignment.PrefixThermalCosts
import PaperAlignment.PrefixThermalSpeed
import Critical.PairSourcePrices

/-! Point and spatial bounds yield a uniform estimate for the differentiated cumulant and the jump. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance thinPathFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {n i j : ℕ} {a b c d x y u e K H z₁ γ : ℝ}
local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length

variable {r : Track v}


open Force Force.Mean Force.Mean.PairPath

private theorem sum_bound_σ (F : Fin n → ℂ) {A : ℝ} (h : ∀ i, ‖F i‖ ≤ A) :
    ‖∑ i, F i‖ ≤ n*A := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (s := Finset.univ)
    fun i _ => h i).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem path_costs_σ {D K A κ γ : ℝ} {a : ℕ} (hK : 0 ≤ K) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hk : 0 < κ) (hg : 0 < γ) (m : Method q.setup) (P : ProbabilityMeasure Ω)
    (hn : 2 ≤ n) (hu : n ≤ 4) (ha : a+2 ≤ 255*(n+1)) (o : PairPath.Order n) :
    ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      v.p.i.length = l → ∀ y, r.logRadius r.k ≤ y → r.SlotPrices_σ n D K A κ γ y →
      r.Speed_σ o y (tiny l^a) ∧ r.Steps_σ o (tiny l^1800) := by
  have ht : 0 < n := by omega
  filter_upwards [eventually_ge_atTop (1:ℝ),
    weighted_eventually (mul_nonneg (Nat.cast_nonneg n) hA)
      (mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (cumulantWeightSum_nonneg (Fin n)) hD))
      hg hn hu ha (by omega),
    weighted_eventually (add_nonneg hK hK)
      (replaceCost_nonneg n zero_le_one zero_le_one) hk hn hu
      (by decide : 1800+2 ≤ 3072) le_rfl] with l hl h₁ h₂
  intro s v r he y hy h
  subst l
  constructor
  · intro j hj x hx hxy
    obtain ⟨hs,hd⟩ := h.slots j hj x hx hxy
    refine h₁ (x := x) (C := generator_σ (law P : Measure (Space Ω))
      (r.field j x) (r.velocity j x) x) ?_ ?_ o
    · intro z p q
      exact (sum_bound_σ _ (fun i => h.flux j hj x hx i z p q)).trans_eq (by ring)
    · intro z
      exact (sum_bound_σ _ (fun i => hs.main hd ht i z)).trans_eq (by ring)
  · intro j hj
    have hu : r.logRadius (j+1) ≤ y := le_trans
      (Real.log_le_log (Real.sqrt_pos.mpr (v.p.r.pos _)) (Real.sqrt_le_sqrt
        (v.p.r.increasing hj (r.prior.trans v.inside.le)))) hy
    have hf := h.kernel _ hj.le _ (r.incoming hj)
    have hg' := h.kernel _ hj _ (r.outgoing hj)
    have hs := (h.slots _ hj.le _ (r.incoming hj) hu).1
    have hu' := (h.slots _ hj _ (r.outgoing hj) hu).1
    exact h₂ (hg'.diff hf) (hs.jump hu' ht hl (h.changes j hj)) o

theorem path_prices_σ (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles)
    {f : ℝ} (hf : 0 < f) (ht : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c)
    {a : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 4) (ha : a+2 ≤ 255*(n+1)) (o : PairPath.Order n) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      v.p.Origin W φ L B → v.p.i.length = l → ∀ y, r.logRadius r.k ≤ y → r.Peel_σ f z₁ K c y →
      r.Speed_σ o y (tiny l^a) ∧ r.Steps_σ o (tiny l^1800) := by
  obtain ⟨K,hK,hs⟩ := Peel_σ.estimates W φ m L B hf hu hc
  obtain ⟨D,C,A,κ,γ,hD,hC,hA,hκ,hγ,h⟩ :=
    slot_prices_σ W φ m L B hm ht (half_pos hc) (by omega) hn'
  refine ⟨K,hK,?_⟩
  filter_upwards [hs,h,path_costs_σ hC hD hA hκ hγ m P hn hn' ha o] with l he hh hv
  intro s v r ho hl y hy hp
  exact hv r hl y hy (hh r ho hl y (he r ho hl y hp))


end Critical.Shield.Alarm.OffBall.Source.Scan.Track
