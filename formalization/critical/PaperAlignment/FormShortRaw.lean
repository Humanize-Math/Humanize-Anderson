import Critical.JointScanRaw
import PaperAlignment.FormShortChanges
import PaperAlignment.FormShortTicket

/-! Combine the charges for the initial value and the successive changes. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance thinSelection171Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {T f z₁ c M α : ℝ}


theorem raw_changes_σ (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W φ L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < c) (hf : 0 < f)
    (hp : PointEstimates_σ v f z₁ c) (M : ℝ)
    (hmic : ∀ n, (v n).site.microscopic) (t : Timing v) (a : RareWeightedProbeFamily)
    (hα : 0 < α) (h₁ : σₕ ≤ α) (h₂ : α ≤ 1/4) (hm : Vanishing v a hα)
    (hr : InitialPrice W φ v M a hα) :
    let b := Flux.early t a hα h₂
    Changes v M a hα (siteRaw W φ v b.left b.right) := by
  intro b
  obtain ⟨D,hD,hh⟩ := centered_price_σ h hl hb hor hlen hmv hz₁ hu ha hf hp M b h₁
    (fun n => Base.micro (hmic n)) (fun _ => Eventually.of_forall fun _ => Nat.zero_le _)
  refine ⟨D,4,hD.le,?_⟩
  filter_upwards [hm,hr] with j hj hq
  intro R Q i k u
  have hs := paid_sum hlen (hh j R Q i k) (hq R Q i k)
    (Z := fun n z => comparison hα (Base.micro (hmic n)) j (a.asLp R i) (a.asLp Q k) z +
      initial W φ hα (v n) j (a.asLp R i) (a.asLp Q k) z)
    (Eventually.of_forall fun _ _ => rfl)
  refine mean_shift hs (hj R Q i k) ?_
  filter_upwards [Flux.raw_difference hor hlen t a hα h₂ j R Q i k] with n hn
  intro z
  rw [hn z]
  have he (ω : Space Ω) : ⟪(v n).observedAt j hα ω (a.asLp R i),a.asLp Q k⟫_ℝ =
      sample hα (v n) j (a.asLp R i) (a.asLp Q k) ((v n).effAt j) ω :=
    Flux.tested (hor n) j hα ω _ _
  simp_rw [he]
  change sample hα (v n) j (a.asLp R i) (a.asLp Q k) ((v n).effAt j) z -
    sample hα (v n) j (a.asLp R i) (a.asLp Q k) (raw W φ (v n)) z = _
  dsimp only [comparison,Base.micro,initial,centeredKernelStatistic]
  ring

end Critical.Shield.Alarm.OffBall.Source.Scan
