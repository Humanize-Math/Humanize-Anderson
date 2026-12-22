import Critical.JointScanFirstShift
import Critical.JointScanFirstPrice

/-! Initial concentration at every fixed weighted test. The tests
are normalized only when both of their weights are nonzero. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Decay
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 163000


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {T H c M α : ℝ}


def Size (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B H : ℝ)
    (v : ℕ → Visit (law P : Measure (Space Ω)) scope) : Prop :=
  ∀ᶠ n in atTop, ∃ c : ℝ, (v n).p.Born W φ L B c ∧
    (v n).p.i.strength ≤ 2*Real.pi ∧
    |c-1| * (v n).p.i.ε^2 * Real.sqrt (v n).p.i.length ≤ H

theorem centered_price (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W φ L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hH : 0 ≤ H) (hsize : Size W φ L B H v) (M : ℝ)
    (hmic : ∀ n, (v n).site.microscopic) (t : Timing v) (b : Alarm.Schedule v)
    (hα : 1/8 ≤ b.α) (j R Q i k : ℕ) :
    Paid v M (fun n => centered b.pos (v n) j (b.a.asLp R i) (b.a.asLp Q k)) (fun _ => 0) := by
  obtain ⟨T,hT,ht⟩ := Scan.weighted (m := m) (P := P) b.pos hα (by linarith only [b.small])
  obtain ⟨C,N,hC,hc⟩ := cells W φ m h hl hb hH (zero_le_one.trans hT)
  let e := b.endpoint j R i
  let g := b.endpoint j Q k
  let A := Scan.weight e g
  let Y (n : ℕ) := centered b.pos (v n) j (b.a.asLp R i) (b.a.asLp Q k)
  have hn : 0 ≤ A := mul_nonneg (rareWeightedProbeNorm_nonneg _ (b.a.compact R i))
    (rareWeightedProbeNorm_nonneg _ (b.a.compact Q k))
  change Paid v M Y (fun _ => 0)
  rcases hn.eq_or_lt with he|ha'
  · have hh : b.a.asLp R i = 0 ∨ b.a.asLp Q k = 0 :=
      (mul_eq_zero.mp he.symm).imp (asLp_zero _ _ _) (asLp_zero _ _ _)
    refine ⟨fun _ => 0,tendsto_const_nhds,rate M+1,by linarith,?_⟩
    filter_upwards with n
    have hz (z) : Y n z = 0 := by
      rcases hh with hh|hh <;>
        simp [Y,centered,Scan.sample,centeredKernelStatistic,hh,Flux.input,Flux.pair_apply]
    simp [hz]
  have hprice : Paid v M (fun n z => A⁻¹*Y n z) (fun _ => 0) := by
    refine limit_paid t hlen hmic hC ?_
    have hper := Visit.period hlen (fun n => (hor n).high)
    filter_upwards [hsize,hlen.eventually_ge_atTop N,
      eventually_compactSupport_subset_rareCenteredOpenCell hper e.compact,
      eventually_compactSupport_subset_rareCenteredOpenCell hper g.compact] with n hn hN he hg
    obtain ⟨c,hc',hs,hb'⟩ := hn
    obtain ⟨d,hstop,hd⟩ := ht (v n) j e g he hg ha'
    refine ⟨test _ d,hc hc' hN hs hb' d ((earlier _ j).trans_eq hstop.symm),?_⟩
    exact test_law b.pos hc' hmv j e g he hg d hd
  obtain ⟨u,hu,J,hJ,hpaid⟩ := hprice
  refine ⟨fun n => u n*A,by simpa only [zero_mul] using hu.mul_const A,J,hJ,?_⟩
  filter_upwards [hpaid] with n hn
  refine (measure_mono ?_).trans hn
  intro z hz
  change _ < ‖A⁻¹*Y n z‖
  rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr ha'.le),← div_eq_inv_mul,lt_div_iff₀ ha',
    zero_add]
  simpa only [zero_add] using hz

end Critical.Shield.Alarm.OffBall.Source.Boot
