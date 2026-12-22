import Critical.JointScanSeries
import Critical.AlarmFluxRaw

/-! Ordinary (unmarked) changes from the retained cut. The correction
from undoing centering is precisely the deterministic mean at the
pre-change endpoint. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {T f z₁ c M α : ℝ}

def Vanishing (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (d : RareWeightedProbeFamily)
    (ha : 0 < α) : Prop :=
  ∀ᶠ j in atTop, ∀ R Q i k,
    Tendsto (fun n => ∫ z, ⟪(v n).observedAt j ha z (d.asLp R i),d.asLp Q k⟫_ℝ
      ∂supply P) atTop (𝓝 0)

theorem mean_shift {X Y : ℕ → Space Ω → ℝ} {a : ℕ → ℝ}
    (hy : Paid v M X a) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ z, Y n z = X n z + e n) : Paid v M Y a := by
  obtain ⟨u,hu,J,hJ,hp⟩ := hy
  refine ⟨fun n => u n + ‖e n‖,by simpa only [norm_zero,add_zero] using hu.add he.norm,
    J,hJ,?_⟩
  filter_upwards [h,hp] with n hn hs
  refine (measure_mono ?_).trans hs
  intro z hz
  change a n + (u n + ‖e n‖) < ‖Y n z‖ at hz
  rw [hn z,← add_assoc] at hz
  exact lt_of_add_lt_add_right (hz.trans_le (norm_add_le _ _))

theorem cut_changes (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W φ L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < c) (hf : 0 < f)
    (hp : PointEstimates v f z₁ c) (M : ℝ)
    (step : ∀ n, (v n).Retained) (t : Timing v) (a : RareWeightedProbeFamily)
    (hα : 0 < α) (h₁ : 1/8 ≤ α) (h₂ : α ≤ 1/4) (hm : Vanishing v a hα) :
    Changes v M a hα ((Flux.late t a hα h₂ hlen).cutReading step) := by
  let b := Flux.late t a hα h₂ hlen
  obtain ⟨D,hD,hh⟩ := centered_price h hl hb hor hlen hmv hz₁ hu ha hf hp M b h₁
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
