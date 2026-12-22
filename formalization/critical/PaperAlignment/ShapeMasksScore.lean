import PaperAlignment.ShapeMasksScan
import Critical.ScoreFaults

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance maskVaryScoreOrdinary : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  (r : Track v) {j : ℕ} {x : ℝ}

variable {α T : ℝ} (ha : 0 < α)

private theorem vary_offset_law (h : v.p.Origin W φ L B) (hmv : MovingProbes m)
    (a : Base v) (i j : ℕ) (hj : a.p ≤ v.j-j)
    (e g : Endpoint) (he : tsupport e.f ⊆ rareCenteredOpenCell (1/v.radius))
    (hg : tsupport g.f ⊆ rareCenteredOpenCell (1/v.radius))
    (d : Probe v.radius T)
    (hd : ∀ V, d.eval V = (weight e g)⁻¹ *
      Flux.pair (profile ha v i e he) (profile ha v i g hg) V) (t : ℝ) :
    (supply P).real {z | t < |(weight e g)⁻¹ * offset ha a i j e.test g.test z|} =
      (supply P).real {z | t < |gain a j d z|} := by
  let c := (weight e g)⁻¹
  let F := profile ha v i e he
  let G := profile ha v i g hg
  let T := torusTranslationIsometry v.site.z
  have hc : ∀ V z,
      c * centeredKernelStatistic (supply P) (sample ha v i e.test g.test V) z =
        amount (supply P) c (T F) (T G) V z := by
    intro V z
    simp only [amount,centeredKernelStatistic,sample_eq ha i e g he hg,mul_sub,integral_const_mul]
    rfl
  have hh : ∀ V z, centeredKernelStatistic (supply P) (fun u => d.eval (V u)) z =
      amount (supply P) c F G V z := by
    intro V z
    simp only [centeredKernelStatistic,amount,hd]
    rfl
  have h₀ : v.j-j ≤ (full v).k := Nat.sub_le _ _
  have hx : top v j ∈ Icc ((full v).logRadius (v.j-j)) ((full v).logRadius (v.j-j+1)) :=
    right_mem_Icc.mpr ((full v).ordered _ h₀)
  have heq := coupled_law (full v) h hmv hj h₀ a.inside hx c F G v.site.z t
  dsimp only at heq
  rw [top_field h.regular] at heq
  change (supply P).real {z | t < |c * offset ha a i j e.test g.test z|} = _
  simp only [offset,gain,reading,mul_sub,hc,hh]
  exact heq

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {f z₁ c : ℝ}

theorem vary_offset_price (hχ : OnSegment χ φ ψ) (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W (χ n) L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c) (hf : 0 < f)
    (hp : PointEstimates v f z₁ c) (M : ℝ) (hα : 1/8 ≤ α) (hα' : α ≤ 1)
    (a : ∀ n, Base (v n)) (hstart : ∀ j, ∀ᶠ n in atTop, (a n).p ≤ (v n).j-j) :
    ∃ D : ℝ, 0 < D ∧ ∀ i j, i ≤ j → ∀ k : RareWeakPDETest,
      Paid v M (fun n => offset ha (a n) i j k.asLp k.asLp)
        (fun n => Mark.cost D ((v n).relative j) k) := by
  obtain ⟨T,hT,ht⟩ := weighted (m := m) (P := P) ha hα hα'
  obtain ⟨K,D,hK,hD,hh⟩ := vary_paid W φ ψ m hχ h hl hb hz₁ hu hc hf (zero_le_one.trans hT) M
  refine ⟨D,hD,?_⟩
  intro i j hij k
  let e := Mark.endpoint k
  let A := Mark.unitSize k
  let Y (n : ℕ) := offset ha (a n) i j k.asLp k.asLp
  have hn : 0 ≤ A := mul_self_nonneg _
  change Paid v M Y (fun n => D*(v n).relative j ^ 2*(1+|Real.log ((v n).relative j)|)^4*A)
  rcases hn.eq_or_lt with he|ha'
  · have hh := Mark.zero_test k he.symm
    refine ⟨fun _ => 0,tendsto_const_nhds,Alarm.rate M+1,by linarith,?_⟩
    filter_upwards with n
    have hz (z) : Y n z = 0 := by
      simp [Y,offset,sample,centeredKernelStatistic,hh,Flux.input,Flux.pair_apply]
    simp [← he,hz]
  have hprice : Paid v M (fun n z => A⁻¹*Y n z)
      (fun n => D*(v n).relative j ^ 2*(1+|Real.log ((v n).relative j)|)^4) := by
    refine hh hor hlen a j _ ?_
    have hper := Visit.period hlen (fun n => (hor n).high)
    filter_upwards [hstart j,point_segments hp a j hK,
      eventually_compactSupport_subset_rareCenteredOpenCell hper e.compact] with n hj hs he
    obtain ⟨d,hstop,hd⟩ := ht (v n) i e e he he ha'
    have hle : top (v n) j ≤ top (v n) i := Real.log_le_log
      (Real.sqrt_pos.mpr ((v n).stamp_pos j)) (Real.sqrt_le_sqrt
        ((v n).p.r.increasing (Nat.succ_le_succ (Nat.sub_le_sub_left hij _))
          (Nat.succ_le_succ (Nat.sub_le _ _) |>.trans (v n).inside)))
    exact ⟨hj,hs,d,hle.trans_eq hstop.symm,vary_offset_law ha (hor n) hmv (a n) i j hj e e he he d hd⟩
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
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance maskVaryScoreLight : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance maskVaryScoreOdds0 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance maskVaryScoreOdds1 : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000
open ProbabilityTheory Method OffBall.Source Mass
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {b : Visit (law P : Measure (Space Ω)) scope}
  {ω : Space Ω} {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {α : ℝ}

  {T f z₁ c M : ℝ} {a : ∀ n, Scan.Base (v n)}


open Scan

variable {z : ℕ → Space Ω}

theorem vary_light (hor : ∀ n, (v n).p.Origin W (χ n) L B) (hlen : Tendsto (length v) atTop atTop)
    (h : Faint v) (t : Timing v) (ha : 0 < α) (hα : 1/8 ≤ α) (k : RareWeakPDETest)
    {D : ℝ} (h₀ : ∀ i j, i ≤ j → ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ‖Scan.offset ha (a n) i j k.asLp k.asLp (z n)‖ ≤ Mark.cost D ((v n).relative j) k + E n) :
    Light v ha k z := by
  let X (i j n : ℕ) := Scan.offset ha (a n) i j k.asLp k.asLp (z n)
  let Y (i j n : ℕ) := |∫ u, value ha (v n) i j k u ∂supply P|
  let u (j : ℕ) := j/2+1
  have hu (j : ℕ) : u j ≤ j+1 := Nat.succ_le_succ (Nat.div_le_self _ _)
  have hc := Mark.cost_limit t D k
  have hh : Tendsto (fun p : ℕ × ℕ => |X (u p.1) (p.1+1) p.2|) rareIteratedLimit (𝓝 0) := by
    refine quiet hc (fun j => ?_)
    simpa only [X,Real.norm_eq_abs] using h₀ _ _ (hu j)
  have hg : Tendsto (fun p : ℕ × ℕ => |X (u p.1) (u p.1) p.2|) rareIteratedLimit (𝓝 0) := by
    refine quiet (hc.comp midway) (fun j => ?_)
    simpa only [X,Function.comp_apply,Real.norm_eq_abs,u] using h₀ _ _ (le_refl (u j))
  have hy : Tendsto (fun p : ℕ × ℕ => Y (u p.1) (p.1+1) p.2) rareIteratedLimit (𝓝 0) :=
    tendsto_rareIteratedLimit_of_fixed_limits (fun j => h ha hα (hu j) k) tendsto_const_nhds
  have hy' : Tendsto (fun p : ℕ × ℕ => Y (u p.1) (u p.1) p.2) rareIteratedLimit (𝓝 0) :=
    tendsto_rareIteratedLimit_of_fixed_limits (fun j => h ha hα (le_refl (u j)) k) tendsto_const_nhds
  have hx := (middle_time t).const_mul (2 * fee q α * ‖k.asLp‖ * α * TestingScale.energy k)
  have hr := (delay_ratio t).mul_const (fee q α * ‖k.asLp‖ * ‖k.asLp‖)
  have hf := (hx.add (((hh.add hg).add hy).add hy')).add hr
  simp only [add_zero,mul_zero,zero_mul] at hf
  let w := Alarm.windows v z
  have hp : Tendsto (fun n => (w n).L) atTop atTop := by
    simpa only [one_div] using Visit.period hlen (fun n => (hor n).high)
  let r := Direct.cleanScale hp
  intro ε hε
  filter_upwards [hf.eventually (gt_mem_nhds hε),
    iterated_second.eventually (r.vanishing.eventually (gt_mem_nhds zero_lt_one)),
    iterated_second.eventually (r.ready k)] with p hh ht hr
  obtain ⟨f,hf,_,_,he⟩ := hr
  exact (shift (hor p.2) ht.le ha (a p.2) (hu p.1) k (z p.2) f hf he).trans hh.le

end Critical.Shield.Alarm.Selection
end

noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance maskVaryScoreFaults : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance maskVaryScoreOdds2 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance maskVaryScoreOdds3 : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000
open ProbabilityTheory Method OffBall.Source Mass
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {b : Visit (law P : Measure (Space Ω)) scope}
  {ω : Space Ω} {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {α : ℝ}

  {T f z₁ c M : ℝ} {a : ∀ n, Scan.Base (v n)}


open Scan
set_option maxRecDepth 3100

theorem vary_light_faults (hor : ∀ n, (v n).p.Origin W (χ n) L B)
    (hlen : Tendsto (length v) atTop atTop) (hf : Faint v)
    (t : Timing v) (ha : 0 < α) (hα : 1/8 ≤ α) (d : Direct.List)
    {D : ℝ} (h : ∀ i j, i ≤ j → ∀ k : RareWeakPDETest,
      Paid v M (fun n => Scan.offset ha (a n) i j k.asLp k.asLp)
        (fun n => Mark.cost D ((v n).relative j) k)) :
    ∃ b : Faults v M, ∀ ρ z, StrictMono ρ → b.Skips ρ z → ∀ i,
      Light (v ∘ ρ) ha (d.probe i) z := by
  let X (u : ℕ × ℕ × ℕ) (n : ℕ) := Scan.offset ha (a n) u.1 u.2.1
    (d.probe u.2.2).asLp (d.probe u.2.2).asLp
  let C (u : ℕ × ℕ × ℕ) n := Mark.cost D ((v n).relative u.2.1) (d.probe u.2.2)
  have he (u : ℕ × ℕ × ℕ) (hu : u.1 ≤ u.2.1) : Paid v M (X u) (C u) :=
    h u.1 u.2.1 hu (d.probe u.2.2)
  obtain ⟨b,hb⟩ := Faults.collect he
  refine ⟨b,?_⟩
  intro ρ z hρ hz i
  have ht : Timing (v ∘ ρ) := ⟨t.delay,t.positive,t.phase.comp hρ.tendsto_atTop,
    t.steps.comp hρ.tendsto_atTop⟩
  exact vary_light (a := fun n => a (ρ n)) (D := D) (fun n => hor (ρ n)) (hlen.comp hρ.tendsto_atTop)
    (hf.sub hρ) ht ha hα _ (fun j k hjk => hb ρ z hρ hz (j,k,i) hjk)

theorem vary_marks_faults {K : ℝ} (b : Marks v M K) :
    ∃ d : Faults v M, ∀ ρ z, StrictMono ρ → d.Skips ρ z → ∀ i, Tendsto (fun p : ℕ × ℕ => (v (ρ p.2)).markedAt (p.1+1) b.pos (b.probes.probe i).asLp (z p.2))
      rareIteratedLimit (𝓝 (b.c*‖(b.probes.probe i).asLp‖^2)) := by
  choose E hE he using b.tests
  choose N hN using fun i => eventually_atTop.mp (he i)
  let Y (u : ℕ × ℕ) n (ω : Space Ω) :=
    (v n).markedAt (u.2+1) b.pos (b.probes.probe u.1).asLp ω -
      b.c*‖(b.probes.probe u.1).asLp‖^2
  have hh (u : ℕ × ℕ) (hu : N u.1 ≤ u.2) : Paid v M (Y u) (fun _ => E u.1 u.2) :=
    hN _ _ hu
  obtain ⟨d,hd⟩ := Faults.collect hh
  refine ⟨d,fun ρ z ht hz i => rareIteratedLimit_tendsto_iff.mpr fun ε hε => ?_⟩
  filter_upwards [eventually_ge_atTop (N i),
    (hE i).eventually (gt_mem_nhds (half_pos hε))] with j hj hh
  obtain ⟨f,hf,hb⟩ := hd ρ z ht hz (i,j) hj
  filter_upwards [hb,hf.eventually (gt_mem_nhds (half_pos hε))] with n hn hm
  rw [dist_eq_norm]
  exact hn.trans_lt (by linarith only [hh,hm])

end Critical.Shield.Alarm.Selection
end
