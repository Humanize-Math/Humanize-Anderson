import Critical.JointScanChanges
import PaperAlignment.FormShortSeries

/-! Subtract the final mean from a stopped weighted reading. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance thinSelection161Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {T f z₁ c M α : ℝ}

theorem cut_changes_σ (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W φ L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < c) (hf : 0 < f)
    (hp : PointEstimates_σ v f z₁ c) (M : ℝ)
    (step : ∀ n, (v n).Retained) (t : Timing v) (a : RareWeightedProbeFamily)
    (hα : 0 < α) (h₁ : σₕ ≤ α) (h₂ : α ≤ 1/4) (hm : Vanishing v a hα) :
    Changes v M a hα ((Flux.late t a hα h₂ hlen).cutReading step) := by
  let b := Flux.late t a hα h₂ hlen
  obtain ⟨D,hD,hh⟩ := centered_price_σ h hl hb hor hlen hmv hz₁ hu ha hf hp M b h₁
    (fun n => Base.grain (step n)) (grain_before step hlen t)
  refine ⟨D,4,hD.le,?_⟩
  filter_upwards [hm] with j hj
  intro R Q i k u
  refine mean_shift (hh j R Q i k) (hj R Q i k) ?_
  filter_upwards [Flux.cut_difference hor hlen step t a hα h₂ j R Q i k] with n hn
  intro z
  rw [hn z]
  have he (ω : Space Ω) : ⟪(v n).observedAt j hα ω (a.asLp R i),a.asLp Q k⟫_ℝ =
      sample hα (v n) j (a.asLp R i) (a.asLp Q k) ((v n).effAt j) ω :=
    Flux.tested (hor n) j hα ω _ _
  simp_rw [he]
  have hc : (full (v n)).field (Base.grain (step n)).p (Base.grain (step n)).a =
      (step n).effective := (full (v n)).cut _
  rw [comparison,hc]
  change sample hα (v n) j (a.asLp R i) (a.asLp Q k) ((v n).effAt j) z -
    centeredKernelStatistic (supply P)
      (sample hα (v n) j (a.asLp R i) (a.asLp Q k) ((step n).effective)) z =
    centeredKernelStatistic (supply P)
      (sample hα (v n) j (a.asLp R i) (a.asLp Q k) ((v n).effAt j)) z -
      centeredKernelStatistic (supply P)
        (sample hα (v n) j (a.asLp R i) (a.asLp Q k) ((step n).effective)) z + _
  unfold centeredKernelStatistic
  ring

end Critical.Shield.Alarm.OffBall.Source.Scan
