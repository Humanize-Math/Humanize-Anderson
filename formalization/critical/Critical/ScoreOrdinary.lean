import Critical.ScoreInterleave
import Critical.AlarmFluxTests
import Critical.JointScanSeries

/-! Compare two earlier cuts of one path against exactly the same
quadratic test. The heat time belongs to the coarser of the two cuts,
so the initial random reading cancels without any clipping error. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  (r : Track v) {j : ℕ} {x : ℝ}

variable {α T : ℝ} (ha : 0 < α)

def offset (a : Base v) (i j : ℕ) (f g : EuclideanRealL2) (z : Space Ω) :=
  centeredKernelStatistic (supply P) (sample ha v i f g (v.effAt j)) z -
    centeredKernelStatistic (supply P)
      (sample ha v i f g ((full v).field a.p a.a)) z

private theorem offset_law (h : v.p.Origin W φ L B) (hmv : MovingProbes m)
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

theorem offset_price (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W φ L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c) (hf : 0 < f)
    (hp : PointEstimates v f z₁ c) (M : ℝ) (hα : 1/8 ≤ α) (hα' : α ≤ 1)
    (a : ∀ n, Base (v n)) (hstart : ∀ j, ∀ᶠ n in atTop, (a n).p ≤ (v n).j-j) :
    ∃ D : ℝ, 0 < D ∧ ∀ i j, i ≤ j → ∀ k : RareWeakPDETest,
      Paid v M (fun n => offset ha (a n) i j k.asLp k.asLp)
        (fun n => Mark.cost D ((v n).relative j) k) := by
  obtain ⟨T,hT,ht⟩ := weighted (m := m) (P := P) ha hα hα'
  obtain ⟨K,D,hK,hD,hh⟩ := paid W φ m h hl hb hz₁ hu hc hf (zero_le_one.trans hT) M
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
    exact ⟨hj,hs,d,hle.trans_eq hstop.symm,offset_law ha (hor n) hmv (a n) i j hj e e he he d hd⟩
  obtain ⟨u,hu,J,hJ,hpaid⟩ := hprice
  refine ⟨fun n => u n*A,by simpa only [zero_mul] using hu.mul_const A,J,hJ,?_⟩
  filter_upwards [hpaid] with n hn
  refine (measure_mono ?_).trans hn
  intro z hz
  change _ < ‖A⁻¹*Y n z‖
  rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr ha'.le),← div_eq_inv_mul,lt_div_iff₀ ha',add_mul]
  exact hz

end Critical.Shield.Alarm.OffBall.Source.Scan
