import Critical.JointScanCentered

/-! A single scalar small-threshold hypothesis along the surveyed
arcs buys all countably many normalized ordinary centered changes.
The price constant is independent of the two test boxes. -/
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

def PointEstimates (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (f z₁ c : ℝ) : Prop :=
  ∀ K > 0, ∀ᶠ n in atTop, ∀ j ≤ (v n).j, ∀ x ∈
    Icc ((full (v n)).logRadius j) ((full (v n)).logRadius (j+1)),
    SmallPoints (supply P) ((full (v n)).field j x) (Force.eighth x)
      (Real.exp x) (length v n) (roughThreshold f (length v n) 4) z₁ K c

theorem point_segments (hp : PointEstimates v f z₁ c) (a : ∀ n, Base (v n))
    (j : ℕ) {K : ℝ} (hk : 0 < K) :
    ∀ᶠ n in atTop, SmallSegment (full (v n)) (a n).p ((v n).j-j) (a n).a (top (v n) j) f z₁ c K := by
  filter_upwards [hp K hk] with n hn
  exact fun l hl x _ hx => hn _ ((Finset.mem_Icc.mp hl).2.trans (Nat.sub_le _ _)) x hx

theorem asLp_zero (a : RareWeightedProbeFamily) (R i : ℕ)
    (h : rareWeightedProbeNorm (a.test R i) = 0) : a.asLp R i = 0 := by
  have he := eq_zero_of_rareWeightedProbeNorm_eq_zero _ (a.compact R i) h
  apply Lp.ext
  filter_upwards [a.coe_asLp R i,Lp.coeFn_zero ℝ 2 (volume : Measure (Coordinates 4))] with x hx h0
  rw [hx,he,h0]
  rfl

theorem centered_price (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W φ L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < c) (hf : 0 < f)
    (hp : PointEstimates v f z₁ c) (M : ℝ) (b : Alarm.Schedule v) (hα : 1/8 ≤ b.α)
    (a : ∀ n, Base (v n)) (hstart : ∀ j, ∀ᶠ n in atTop, (a n).p ≤ (v n).j-j) :
    ∃ D : ℝ, 0 < D ∧ ∀ j R Q i k,
      Paid v M (fun n => comparison b.pos (a n) j (b.a.asLp R i) (b.a.asLp Q k))
        (fun n => bill b.a (j,R,Q,i,k) D 4 ((v n).relative j)) := by
  obtain ⟨T,hT,ht⟩ := weighted (m := m) (P := P) b.pos hα (by linarith only [b.small])
  obtain ⟨K,D,hK,hD,hh⟩ := paid W φ m h hl hb hz₁ hu ha hf (zero_le_one.trans hT) M
  refine ⟨D,hD,?_⟩
  intro j R Q i k
  let e := b.endpoint j R i
  let g := b.endpoint j Q k
  let A := weight e g
  let Y (n : ℕ) := comparison b.pos (a n) j (b.a.asLp R i) (b.a.asLp Q k)
  have hn : 0 ≤ A := mul_nonneg (rareWeightedProbeNorm_nonneg _ (b.a.compact R i))
    (rareWeightedProbeNorm_nonneg _ (b.a.compact Q k))
  change Paid v M Y (fun n => D*(v n).relative j ^ 2*(1+|Real.log ((v n).relative j)|)^4*A)
  rcases hn.eq_or_lt with he|ha'
  · have hh : b.a.asLp R i = 0 ∨ b.a.asLp Q k = 0 :=
      (mul_eq_zero.mp he.symm).imp (asLp_zero _ _ _) (asLp_zero _ _ _)
    refine ⟨fun _ => 0,tendsto_const_nhds,rate M+1,by linarith,?_⟩
    filter_upwards with n
    have hz (z) : Y n z = 0 := by
      rcases hh with hh|hh <;>
        simp [Y,comparison,sample,centeredKernelStatistic,hh,Flux.input,Flux.pair_apply]
    simp [← he,hz]
  have hprice : Paid v M (fun n z => A⁻¹*Y n z)
      (fun n => D*(v n).relative j ^ 2*(1+|Real.log ((v n).relative j)|)^4) := by
    refine hh hor hlen a j _ ?_
    have hper := Visit.period hlen (fun n => (hor n).high)
    filter_upwards [hstart j,point_segments hp a j hK,
      eventually_compactSupport_subset_rareCenteredOpenCell hper e.compact,
      eventually_compactSupport_subset_rareCenteredOpenCell hper g.compact] with n hj hs he hg
    obtain ⟨d,hstop,hd⟩ := ht (v n) j e g he hg ha'
    refine ⟨hj,hs,d,hstop.ge,?_⟩
    exact comparison_law b.pos (hor n) hmv (a n) j hj e g he hg d hd
  obtain ⟨u,hu,J,hJ,hpaid⟩ := hprice
  refine ⟨fun n => u n*A,by simpa only [zero_mul] using hu.mul_const A,J,hJ,?_⟩
  filter_upwards [hpaid] with n hn
  refine (measure_mono ?_).trans hn
  intro z hz
  change _ < ‖A⁻¹*Y n z‖
  rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr ha'.le),← div_eq_inv_mul,lt_div_iff₀ ha',add_mul]
  exact hz

end Critical.Shield.Alarm.OffBall.Source.Scan
