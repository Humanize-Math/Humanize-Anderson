import PaperAlignment.ShapeMasksScan

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance maskVaryJointScanRaw : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {T f z₁ c M α : ℝ}

def VaryInitialPrice (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (χ : ℕ → UnitTorusMollifier) (v : ℕ → Visit (law P : Measure (Space Ω)) scope)
    (M : ℝ) (a : RareWeightedProbeFamily) (hα : 0 < α) : Prop :=
  ∀ᶠ j in atTop, ∀ R Q i k,
    Paid v M (fun n => initial W (χ n) hα (v n) j (a.asLp R i) (a.asLp Q k)) (fun _ => 0)

theorem vary_raw_changes (hχ : OnSegment χ φ ψ) (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W (χ n) L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < c) (hf : 0 < f)
    (hp : PointEstimates v f z₁ c) (M : ℝ)
    (hmic : ∀ n, (v n).site.microscopic) (t : Timing v) (a : RareWeightedProbeFamily)
    (hα : 0 < α) (h₁ : 1/8 ≤ α) (h₂ : α ≤ 1/4) (hm : Vanishing v a hα)
    (hr : VaryInitialPrice W χ v M a hα) :
    let b := Flux.early t a hα h₂
    Changes v M a hα (fun n => siteRaw W (χ n) v b.left b.right n) := by
  intro b
  obtain ⟨D,hD,hh⟩ := vary_centered_price hχ h hl hb hor hlen hmv hz₁ hu ha hf hp M b h₁
    (fun n => Base.micro (hmic n)) (fun _ => Eventually.of_forall fun _ => Nat.zero_le _)
  refine ⟨D,4,hD.le,?_⟩
  filter_upwards [hm,hr] with j hj hq
  intro R Q i k u
  have hs := paid_sum hlen (hh j R Q i k) (hq R Q i k)
    (Z := fun n z => comparison hα (Base.micro (hmic n)) j (a.asLp R i) (a.asLp Q k) z +
      initial W (χ n) hα (v n) j (a.asLp R i) (a.asLp Q k) z)
    (Eventually.of_forall fun _ _ => rfl)
  refine mean_shift hs (hj R Q i k) ?_
  filter_upwards [Flux.vary_raw_difference hor hlen t a hα h₂ j R Q i k] with n hn
  intro z
  rw [hn z]
  have he (ω : Space Ω) : ⟪(v n).observedAt j hα ω (a.asLp R i),a.asLp Q k⟫_ℝ =
      sample hα (v n) j (a.asLp R i) (a.asLp Q k) ((v n).effAt j) ω :=
    Flux.tested (hor n) j hα ω _ _
  simp_rw [he]
  change sample hα (v n) j (a.asLp R i) (a.asLp Q k) ((v n).effAt j) z -
    sample hα (v n) j (a.asLp R i) (a.asLp Q k) (raw W (χ n) (v n)) z = _
  dsimp only [comparison,Base.micro,initial,centeredKernelStatistic]
  ring

end Critical.Shield.Alarm.OffBall.Source.Scan
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Decay
open scoped FixedMass Topology InnerProductSpace NNReal
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance maskVaryJointScanCenteredPrice : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {T H c M α : ℝ}

theorem vary_centered_price (hχ : OnSegment χ φ ψ) (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W (χ n) L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hH : 0 ≤ H) (hsize : VarySize W χ L B H v) (M : ℝ)
    (hmic : ∀ n, (v n).site.microscopic) (t : Timing v) (b : Alarm.Schedule v)
    (hα : 1/8 ≤ b.α) (j R Q i k : ℕ) :
    Paid v M (fun n => centered b.pos (v n) j (b.a.asLp R i) (b.a.asLp Q k)) (fun _ => 0) := by
  obtain ⟨T,hT,ht⟩ := Scan.weighted (m := m) (P := P) b.pos hα (by linarith only [b.small])
  obtain ⟨C,N,hC,hc⟩ := segment_cellsAt W φ ψ m h hl hb hH (zero_le_one.trans hT)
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
    obtain ⟨t₀,ht₀,hhχ⟩ := hχ n
    have hno := hc'
    rw [hhχ] at hno
    have hrad := (Real.exp_le_exp.mpr (earlier (v n) 0)).trans (Scan.top_le (v := v n) 0)
    refine ⟨test _ d,hc ht₀ hrad hno hN hs hb' d ((earlier _ j).trans_eq hstop.symm),?_⟩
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
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Decay
open scoped FixedMass Topology InnerProductSpace NNReal
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance maskVaryJointScanInitial : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 235000


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {T H f z₁ c M α : ℝ}


theorem vary_clipped_paid (hor : ∀ n, (v n).p.Origin W (χ n) L B) (hr : rate M < 3)
    {X : ℕ → Space Ω → ℝ}
    (h : ∀ n z, z ∉ changed (χ n) (Seed.copy W 0) B (v n).p.i → X n z = 0) :
    Paid v M X (fun _ => 0) := by
  refine ⟨fun _ => 0,tendsto_const_nhds,3,hr,Eventually.of_forall fun n => ?_⟩
  have hh := (hor n).start
  have hsub : {z | 0 + 0 < ‖X n z‖} ⊆ changed (χ n) (Seed.copy W 0) B (v n).p.i := by
    intro z hz
    by_contra hn
    change 0+0 < ‖X n z‖ at hz
    simp [h n z hn] at hz
  rw [← ofReal_measureReal (μ := (law P : Measure (Space Ω))) (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  refine (measureReal_mono hsub).trans (hh.price.trans (Real.exp_le_exp.mpr ?_))
  change -180 * (v n).p.N ≤ -3*(v n).p.i.length
  linarith only [hh.high,(v n).p.i.length_pos]

theorem vary_initial_price (hχ : OnSegment χ φ ψ) (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W (χ n) L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hmic : ∀ n, (v n).site.microscopic)
    (t : Timing v) (b : Alarm.Schedule v) (hα : 1/8 ≤ b.α)
    (hr : rate M < 3) (hH : 0 ≤ H) (hs : VarySize W χ L B H v) :
    VaryInitialPrice W χ v M b.a b.pos := by
  refine Eventually.of_forall fun j R Q i k => ?_
  let X (n) := centered b.pos (v n) j (b.a.asLp R i) (b.a.asLp Q k)
  let Y (n) := Scan.initial W (χ n) b.pos (v n) j (b.a.asLp R i) (b.a.asLp Q k)
  have hx : Paid v M X (fun _ => 0) := Boot.vary_centered_price hχ h hl hb hor hlen hmv hH hs M
    hmic t b hα j R Q i k
  have hy : Paid v M (fun n z => Y n z - X n z) (fun _ => 0) := by
    refine vary_clipped_paid hor hr (fun n z hz => sub_eq_zero.mpr ?_)
    obtain ⟨_,hc⟩ := (hor n).born
    exact initial_eq b.pos hc j _ _ z hz
  exact paid_sum (Z := Y) hlen hx hy (Eventually.of_forall fun n z => by ring)

theorem vary_raw_changes (hχ : OnSegment χ φ ψ) (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W (χ n) L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < c) (hf : 0 < f)
    (hp : PointEstimates v f z₁ c) (M : ℝ)
    (hmic : ∀ n, (v n).site.microscopic) (t : Timing v) (a : RareWeightedProbeFamily)
    (hα : 0 < α) (h₁ : 1/8 ≤ α) (h₂ : α ≤ 1/4) (hm : Vanishing v a hα)
    (hr : rate M < 3) (hH : 0 ≤ H) (hs : VarySize W χ L B H v) :
    let b := Flux.early t a hα h₂
    Changes v M a hα (fun n => siteRaw W (χ n) v b.left b.right n) :=
  Scan.vary_raw_changes hχ h hl hb hor hlen hmv hz₁ hu ha hf hp M hmic t a hα h₁ h₂ hm
    (vary_initial_price hχ h hl hb hor hlen hmv hmic t (Flux.early t a hα h₂) h₁ hr hH hs)

end Critical.Shield.Alarm.OffBall.Source.Boot
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Decay
open scoped FixedMass Topology InnerProductSpace NNReal
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance maskVaryJointScanRecord : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 152000


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {T J f z₁ c M α : ℝ}

theorem vary_record_changes (hχ : OnSegment χ φ ψ) (h : m.Profiles) (hl : 0 ≤ L+1) (hb : 0 < B)
    (e : ∀ n, AdmissibleRecord W (χ n) q m L B J (v n).p) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < c) (hf : 0 < f)
    (hp : PointEstimates v f z₁ c) (hM : Tendsto (margin v) atTop (𝓝 M))
    (hmic : ∀ n, (v n).site.microscopic) (t : Timing v) (a : RareWeightedProbeFamily)
    (hα : 0 < α) (h₁ : 1/8 ≤ α) (h₂ : α ≤ 1/4) (hm : Vanishing v a hα) :
    let b := Flux.early t a hα h₂
    Changes v M a hα (fun n => siteRaw W (χ n) v b.left b.right n) :=
  Boot.vary_raw_changes hχ h hl hb (fun n => (e n).origin) hlen hmv hz₁ hu ha hf hp M hmic t a hα h₁ h₂ hm
    (Faults.ceiling (fun n => (e n).origin.regular) hM) (by positivity) (vary_size_record hlen e)

end Critical.Shield.Alarm.OffBall.Source.Boot
end
