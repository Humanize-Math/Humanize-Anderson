import PaperAlignment.ShapeAlarmRecord
import PaperAlignment.ShapeScanned
import PaperAlignment.ShapeBoot
import Critical.JointScanRecord

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set Mass
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance maskVaryFluxAnchor : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxRecDepth 3400
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {b : Visit (law P : Measure (Space Ω)) scope} {j : ℕ} {u x y : ℝ}

namespace Flux

theorem vary_inputs (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hl : Tendsto (length v) atTop atTop) (r : Schedule v)
    {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n) (he : ∀ n, r.spent n = s n/(v n).time)
    (d R i : ℕ) :
    ∀ᶠ n in atTop, ∀ ω : Space Ω, input (v n) d r.pos ω (r.a.asLp R i) =
      vector (v n) n (r.endpoint d R i) (hs n) := by
  have hp := Visit.period hl (fun n => (hr n).high)
  filter_upwards [eventually_compactSupport_subset_rareCenteredOpenCell hp (r.a.compact R i),
    r.width_ok d] with n hn hw
  intro ω
  apply endpoint (v n) d ω (r.endpoint d R i) n hn r.pos (hs n)
  have ht : 0 < (v n).time := (v n).p.r.pos _
  change _ = _ + _ * r.width d n
  rw [hw,Schedule.balance,he]
  field_simp

end Flux
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set Mass
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance maskVaryFluxCut : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxRecDepth 3400
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {b : Visit (law P : Measure (Space Ω)) scope} {j : ℕ} {u x y : ℝ}

namespace Flux

theorem vary_cut_difference (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hl : Tendsto (length v) atTop atTop) (step : ∀ n, (v n).Retained)
    (t : Timing v) (a : RareWeightedProbeFamily) {α : ℝ} (ha : 0 < α)
    (hα : α ≤ 1/4) (d R Q i k : ℕ) :
    let r := late t a ha hα hl
    ∀ᶠ n in atTop, ∀ ω : Space Ω,
      let F := input (v n) d ha ω (a.asLp R i)
      let G := input (v n) d ha ω (a.asLp Q k)
      difference v a ha (r.cutReading step) (d,R,Q,i,k) n ω =
        (v n).time * pair F G ((v n).effAt d ω) -
          centeredKernelStatistic (law P : Measure (Space Ω))
            (fun z => (v n).time * pair F G ((step n).effective z)) ω := by
  intro r
  let hs (n : ℕ) : 0 ≤ α*(v n).cut := (mul_pos ha (v n).positive).le
  filter_upwards [vary_inputs hr hl r hs (fun _ => rfl) d R i,
    vary_inputs hr hl r hs (fun _ => rfl) d Q k] with n hF hG
  intro ω F G
  let T := torusTranslationIsometry (v n).site.z
  let Y := r.signs step (Faults.empty v 0)
  have he : Y.f (index (d,R,Q,i,k)) = r.endpoint d R i := by
    change r.left _ = _
    rw [Schedule.left,fromIndex_index]
  have hg : Y.g (index (d,R,Q,i,k)) = r.endpoint d Q k := by
    change r.right _ = _
    rw [Schedule.right,fromIndex_index]
  have h₁ : T (Y.F n (index (d,R,Q,i,k))) = F := by
    rw [Signs.F,he]
    exact (hF ω).symm
  have h₂ : T (Y.G n (index (d,R,Q,i,k))) = G := by
    rw [Signs.G,hg]
    exact (hG ω).symm
  change ⟪(v n).observedAt d ha ω (a.asLp R i),a.asLp Q k⟫_ℝ -
    (step n).centered (T (Y.F n (index (d,R,Q,i,k)))) (T (Y.G n (index (d,R,Q,i,k)))) ω = _
  rw [tested (hr n),h₁,h₂]
  rfl

end Flux
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set Mass
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance maskVaryFluxRaw : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxRecDepth 3400
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {b : Visit (law P : Measure (Space Ω)) scope} {j : ℕ} {u x y : ℝ}

namespace Flux

theorem vary_raw_difference (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hl : Tendsto (length v) atTop atTop)
    (t : Timing v) (a : RareWeightedProbeFamily) {α : ℝ} (ha : 0 < α)
    (hα : α ≤ 1/4) (d R Q i k : ℕ) :
    let r := early t a ha hα
    ∀ᶠ n in atTop, ∀ ω : Space Ω,
      let F := input (v n) d ha ω (a.asLp R i)
      let G := input (v n) d ha ω (a.asLp Q k)
      let I := (v n).p.i
      difference v a ha (fun n => siteRaw W (χ n) v r.left r.right n) (d,R,Q,i,k) n ω =
        (v n).time * pair F G ((v n).effAt d ω) -
          (v n).time * pair F G (torusMultiplication (rawPotential I.strength I.ε
            (Resampling.field (χ n) (Seed.copy W 0) I ω))) := by
  intro r
  let hs (n : ℕ) : 0 ≤ (0:ℝ) := le_rfl
  have he (n : ℕ) : r.spent n = (0:ℝ)/(v n).time := (zero_div _).symm
  filter_upwards [vary_inputs hr hl r hs he d R i,
    vary_inputs hr hl r hs he d Q k] with n hF hG
  intro ω F G I
  change ⟪(v n).observedAt d ha ω (a.asLp R i),a.asLp Q k⟫_ℝ -
    siteRaw W (χ n) v r.left r.right n ω (index (d,R,Q,i,k)) = _
  rw [tested (hr n)]
  congr 1
  have h₁ : F = vector (v n) n (r.left (index (d,R,Q,i,k))) (hs n) := by
    rw [Schedule.left,fromIndex_index]
    exact hF ω
  have h₂ : G = vector (v n) n (r.right (index (d,R,Q,i,k))) (hs n) := by
    rw [Schedule.right,fromIndex_index]
    exact hG ω
  rw [h₁,h₂,raw_pair]
  rfl

end Flux
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance maskVaryJointScanPaid : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {T f z₁ c M : ℝ}

theorem vary_paid (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hχ : OnSegment χ φ ψ)
     (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1)
    (ha : 0 < c) (hf : 0 < f) (htest : 0 ≤ T) (M : ℝ) :
    ∃ K D : ℝ, 0 < K ∧ 0 < D ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : ℕ → Visit (law P : Measure (Space Ω)) s}, (∀ n, (v n).p.Origin W (χ n) L B) →
      Tendsto (length v) atTop atTop → ∀ (a : ∀ n, Base (v n)) (j : ℕ) (Y : ℕ → Space Ω → ℝ),
      (∀ᶠ n in atTop, (a n).p ≤ (v n).j-j ∧
        SmallSegment (full (v n)) (a n).p ((v n).j-j) (a n).a (top (v n) j) f z₁ c K ∧
        ∃ d : Probe (v n).radius T, top (v n) j ≤ d.stop ∧
          ∀ t : ℝ, (supply P).real {z | t < |Y n z|} =
            (supply P).real {z | t < |gain (a n) j d z|}) →
      Paid v M Y (fun n => D*(v n).relative j ^ 2*(1+|Real.log ((v n).relative j)|)^4) := by
  let J := |rate M| + 1
  obtain ⟨K,D,N₀,hK,hD,hp⟩ := segment_tested_path W φ ψ m h hl hb hz₁ hu ha hf htest
    (show (1:ℝ) ≤ 20 by norm_num) (show 0 ≤ J by unfold J; positivity)
  refine ⟨K,D,hK,hD,?_⟩
  intro s v ho hlen a j Y hy
  refine ⟨fun n => error D (length v n),(error_limit D).comp hlen,J,
    by unfold J; linarith only [le_abs_self (rate M)],?_⟩
  filter_upwards [hy,hlen.eventually (eventually_ge_atTop N₀)] with n hn hN
  obtain ⟨hstart,hsmall,d,hstop,he⟩ := hn
  have hr : (v n).relative j ≤ 1 := by
    rw [← top_scale]
    exact (div_le_one (v n).radius_pos).mpr (top_le _)
  obtain ⟨t₀,ht₀,hhχ⟩ := hχ n
  have hno := ho n
  rw [hhχ] at hno
  have hc := hp ht₀ hno hN (full (v n)) d ((a n).segment j hstart) hstop hsmall (top_scale j).le hr
  have heq : reading (full (v n)) d ((v n).j-j) (top (v n) j) =
      centeredKernelStatistic (supply P) (fun u => d.eval ((v n).effAt j u)) := by
    rw [reading,top_field (ho n).regular]
  rw [heq] at hc
  have ha := (he (D*envelope (length v n) ((v n).relative j) 8)).le.trans hc
  rw [← ofReal_measureReal (μ := (law P : Measure (Space Ω))) (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  rw [neg_mul]
  have hid (s r : ℝ) : D*envelope s r 8 = D*r^2*(1+|Real.log r|)^4+error D s := by
    unfold envelope error
    ring
  rw [hid] at ha
  simp only [Real.norm_eq_abs]
  exact ha

end Critical.Shield.Alarm.OffBall.Source.Scan
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance maskVaryJointScanSeries : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {T f z₁ c M α : ℝ}

theorem vary_centered_price (hχ : OnSegment χ φ ψ) (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W (χ n) L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < c) (hf : 0 < f)
    (hp : PointEstimates v f z₁ c) (M : ℝ) (b : Alarm.Schedule v) (hα : 1/8 ≤ b.α)
    (a : ∀ n, Base (v n)) (hstart : ∀ j, ∀ᶠ n in atTop, (a n).p ≤ (v n).j-j) :
    ∃ D : ℝ, 0 < D ∧ ∀ j R Q i k,
      Paid v M (fun n => comparison b.pos (a n) j (b.a.asLp R i) (b.a.asLp Q k))
        (fun n => bill b.a (j,R,Q,i,k) D 4 ((v n).relative j)) := by
  obtain ⟨T,hT,ht⟩ := weighted (m := m) (P := P) b.pos hα (by linarith only [b.small])
  obtain ⟨K,D,hK,hD,hh⟩ := vary_paid W φ ψ m hχ h hl hb hz₁ hu ha hf (zero_le_one.trans hT) M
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
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance maskVaryJointScanChanges : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {T f z₁ c M α : ℝ}

theorem vary_cut_changes (hχ : OnSegment χ φ ψ) (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W (χ n) L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < c) (hf : 0 < f)
    (hp : PointEstimates v f z₁ c) (M : ℝ)
    (step : ∀ n, (v n).Retained) (t : Timing v) (a : RareWeightedProbeFamily)
    (hα : 0 < α) (h₁ : 1/8 ≤ α) (h₂ : α ≤ 1/4) (hm : Vanishing v a hα) :
    Changes v M a hα ((Flux.late t a hα h₂ hlen).cutReading step) := by
  let b := Flux.late t a hα h₂ hlen
  obtain ⟨D,hD,hh⟩ := vary_centered_price hχ h hl hb hor hlen hmv hz₁ hu ha hf hp M b h₁
    (fun n => Base.grain (step n)) (grain_before step hlen t)
  refine ⟨D,4,hD.le,?_⟩
  filter_upwards [hm] with j hj
  intro R Q i k u
  refine mean_shift (hh j R Q i k) (hj R Q i k) ?_
  filter_upwards [Flux.vary_cut_difference hor hlen step t a hα h₂ j R Q i k] with n hn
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
end
