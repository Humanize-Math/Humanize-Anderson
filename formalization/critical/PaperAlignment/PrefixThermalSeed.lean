import PaperAlignment.PrefixThermalCosts
import PaperAlignment.PrefixThermalMeanSeed
import PaperAlignment.PrefixThermalTrack
import PaperAlignment.PrefixLogSeed

/-! Logarithmic seed bound for the mean at the specified time. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance widthSeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1050000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {n i j : ℕ} {a b c d x y u e K H z₁ γ : ℝ}
local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length
open Force Force.Mean

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

open Boot Force.Mean.LogBound

theorem log_mean_seed_σ {D K A κ γ : ℝ} (hK : 0 ≤ K) (hk : 0 < κ)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (hmv : MovingProbes m) :
    ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      AdmissibleRecord W φ q m L B J v.p → v.p.i.length = l → ∀ y, r.logRadius 0 ≤ y →
      r.SlotPrices_σ 1 D K A κ γ y →
      Mean.price_σ (supply P) (r.field 0 (r.logRadius 0)) y ≤ LogBound.scale l*LogBound.budget l 512 := by
  obtain ⟨C,hC,h⟩ := initial_transport_σ
  obtain ⟨U,hU,hu⟩ := Mean.clear_σ
  obtain ⟨T,hT,ht⟩ := mean_seed_height_σ W φ m L B J

  filter_upwards [above (C*U),ht,weighted_bare hK hT hk (by decide : 0 < 1)
    (by decide) (by decide : 512 ≤ 2048),eventually_ge_atTop (1:ℝ)] with l hc hp hs hn
  intro s v r ho hl y hy hw
  subst l
  have hx : r.logRadius 0 ∈ Icc (r.logRadius 0) (r.logRadius (0+1)) :=
    ⟨le_rfl,r.ordered 0 (Nat.zero_le _)⟩
  have hv := r.mean_valid_σ ho.origin hmv (Nat.zero_le _) hx

  have hh : Mean.rawCost (r.logRadius 0) (read
      (tensor_σ (I:=Fin 1) (supply P) (r.field 0 (r.logRadius 0)) (r.logRadius 0))) ≤ LogBound.budget v.p.i.length 512 :=
    hs (hw.kernel 0 (Nat.zero_le _) _ hx) (hp r ho rfl) physicalMeanEndpointOrder
  have he := hu (r.logRadius 0) _ (Mean.first_cont_σ (supply P) (r.logRadius 0) hv.measured)
  refine (h hy hv).trans ((mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left hh hU)) hC).trans ?_)

  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (budget_pos hn _).le


end Critical.Shield.Alarm.OffBall.Source.Scan.Track
