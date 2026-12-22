import PaperAlignment.PrefixThermalSum
import PaperAlignment.PrefixThermalSeed
import PaperAlignment.PrefixThermalJump
import PaperAlignment.PrefixLogSmooth

/-! Mean evolution on all arcs of the contact record. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance thinFlowBound1Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Force Force.Mean



theorem log_mean_prefix_σ (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (hm : m.Profiles) (hmv : MovingProbes m)
    {f : ℝ} (hf : 0 < f) (ht : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c) :
    ∃ K C : ℝ, 0 < K ∧ 0 ≤ C ∧ ∀ᶠ l in atTop,
      ∀ {s : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      AdmissibleRecord W φ q m L B J v.p → v.p.i.length = l →
      ∀ y ∈ Icc (r.logRadius r.k) (r.logRadius (r.k+1)), r.Peel_σ f z₁ K c y →
      ∀ F : ℝ → ℝ, ContinuousOn F (Icc (r.logRadius 0) y) → r.MajorizesMean_σ y F →
        Mean.price_σ (supply P) (r.field r.k y) y ≤ LogBound.firstRate l + C*∫ t in Ioc (r.logRadius 0) y, F t := by
  obtain ⟨C,hC,h⟩ := mean_sum_σ
  obtain ⟨K,hK,hs⟩ := Peel_σ.estimates W φ m (L+1) B hf hu hc
  obtain ⟨D,T,A,κ,γ,_,hT,_,hκ,_,h₁⟩ :=
    slot_prices_σ W φ m (L+1) B hm ht (half_pos hc) (by decide : 0 < 1) (by decide)
  have he := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta))
  refine ⟨K,C,hK,hC,?_⟩
  filter_upwards [hs,h₁,log_mean_seed_σ (D := D) (A := A) (γ := γ) hT hκ W φ m L B J hmv,
    jump_costs_σ (D := D) (A := A) (γ := γ) hT hκ W φ m (L+1) B hmv,
    log_count q.setup.loss.K,he.eventually (eventually_ge_atTop (2*Real.pi))]
    with l hs hslot hseed hjump hcount hπ
  intro s v r ho hl y hy hp F hF hd
  subst l
  have ha := ho.origin
  have hw := hslot r ha rfl y (hs r ha rfl y hp)
  have hj := hjump r ha rfl y hy.1 hw
  have hi := hseed r ho rfl y ((r.mean_start_le le_rfl).trans hy.1) hw
  have hk : (r.k:ℝ) ≤ q.setup.loss.K*v.p.i.length :=
    (Nat.cast_le.mpr (r.prior.trans v.inside.le)).trans
      (v.p.r.count.trans (mul_le_mul_of_nonneg_left ha.start.low q.setup.loss.pos.le))
  obtain ⟨hr,hπ'⟩ := r.small_radii ha hπ le_rfl hy
  exact (h r ha hmv hr hπ' hj F hF hd le_rfl hy le_rfl).trans
    (add_le_add ((add_le_add hi le_rfl).trans (hcount hk)) le_rfl)

end Critical.Shield.Alarm.OffBall.Source.Scan.Track
