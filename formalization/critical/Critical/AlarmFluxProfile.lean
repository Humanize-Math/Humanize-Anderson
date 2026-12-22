import Critical.AlarmFluxShape
import Critical.AlarmFluxLimits
import Critical.AlarmRawMoving

/-! On separated stamps the full deterministic mean proof reduces to
the constant spatial mode of the actual marked multiplier. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}

def zeroMode (v : Visit (law P : Measure (Space Ω)) scope) (d : ℕ) :=
  meanJ (full v) (v.j-d) (Scan.top v d)

theorem nonnegative (h : v.p.Origin W φ L B) (d : ℕ) : 0 ≤ zeroMode v d := by
  refine integral_nonneg fun z => ?_
  have hj : v.j-d ≤ (full v).k := Nat.sub_le _ _
  obtain ⟨p⟩ := (full v).exists_field h.regular hj
    (right_mem_Icc.mpr ((full v).ordered _ hj)) z
  change 0 ≤ (⟪unitVector,Flux.field v (v.j-d) true ((full v).logRadius (v.j-d+1)) z unitVector⟫_ℂ).re
  rw [Flux.state_pair h p,← real_pair,real_inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem test_entry (h : v.p.Origin W φ L B) (d : ℕ) {α : ℝ} (hα : 0 < α)
    (z₀ : Space Ω) (f : UnitTorusDomain) (k : RareWeakPDETest)
    (hf : (f:UnitTorusL2) = (v.site.window z₀).view.adjoint k.asLp) (z : Space Ω) :
    let T := torusFourierHeat (L := 1) _ (mul_pos hα (v.stamp_pos d)).le
    v.markedAt d hα k.asLp z =
      (⟪T f,J (full v) (v.j-d) (Scan.top v d) z (T f)⟫_ℂ).re := by
  intro T
  have hi : Flux.input v d hα z k.asLp = T f := by
    rw [Flux.input_indep v d hα z z₀,Flux.input,← hf,Visit.heatAt,
      terminalSmoothing_eq_torusFourierHeat]
  rw [Flux.marked h,hi]
  rfl

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {c : ℝ}

theorem profile (h : m.Profiles) (hmv : MovingProbes m)
    (hor : ∀ n, (v n).p.Origin W φ L B) (hlen : Tendsto (length v) atTop atTop)
    (t : Timing v)
    (hz : Tendsto (fun p : ℕ × ℕ => zeroMode (v p.2) (p.1+1)) rareIteratedLimit (𝓝 c)) :
    Average v (show (0:ℝ) < 1/4 by norm_num) c := by
  intro k
  obtain ⟨C,N,hC,hc⟩ := Mark.shape W φ m h hmv L B
  obtain ⟨z₀,_⟩ := (Eventually.of_forall (f := ae (supply P)) fun _ => trivial).exists
  let w := Alarm.windows v (fun _ => z₀)
  have hp : Tendsto (fun n => (w n).L) atTop atTop := by
    simpa only [one_div] using Visit.period hlen (fun n => (hor n).high)
  let a := Direct.cleanScale hp
  have hm := (tendsto_nhdsWithin_iff.mp (relative_limit t)).1
  let E := TestingScale.energy k
  have hh := ((hm.pow 2).const_mul C).mul_const (2*‖k.asLp‖ * E)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul] at hh
  have hlim := hz.mul_const (‖k.asLp‖^2)
  let X (p : ℕ × ℕ) :=
    ∫ z, (v p.2).markedAt (p.1+1) (show (0:ℝ) < 1/4 by norm_num) k.asLp z ∂supply P
  let Y (p : ℕ × ℕ) := zeroMode (v p.2) (p.1+1) * ‖k.asLp‖^2
  suffices hh₀ : Tendsto (fun p => X p - Y p) rareIteratedLimit (𝓝 0) by
    simpa only [sub_add_cancel,zero_add] using hh₀.add (show Tendsto Y _ _ from hlim)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ hh
  filter_upwards [iterated_second.eventually (hlen.eventually_ge_atTop N),
    iterated_second.eventually (a.ready k),
    iterated_second.eventually (eventually_support_subset_rareCenteredOpenCell hp k)]
    with p hn hk hs
  obtain ⟨f,hf,hk,_,he⟩ := hk
  let n := p.2
  let d := p.1+1
  let b := v n
  let s := w n
  have hb : 0 < b.time := b.p.r.pos _
  have hn₂ : ‖(f:UnitTorusL2)‖^2 = ‖k.asLp‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    calc
      _ = ⟪(w p.2).view.adjoint k.asLp,(f:UnitTorusL2)⟫_ℝ := congrArg (fun u =>
        ⟪u,(f:UnitTorusL2)⟫_ℝ) hf
      _ = _ := by rw [ContinuousLinearMap.adjoint_inner_left,hk]
  have hn₁ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn₂
  have hj : b.j-d ≤ (full b).k := Nat.sub_le _ _
  have hα : (0:ℝ) < 1/4 := by norm_num
  have ht := mul_pos hα (b.stamp_pos d)
  let T := torusFourierHeat (L := 1) _ ht.le
  have hx : Scan.top b d ∈ Icc ((full b).logRadius (b.j-d)) ((full b).logRadius (b.j-d+1)) :=
    right_mem_Icc.mpr ((full b).ordered _ hj)
  have h₀ := hc (hor n) hn (full b) _ hj _ hx ht (by rw [Scan.top_time]) f (s.testC k)
    (by rw [hf]; exact s.test_lift k hs)
  dsimp only at h₀
  have heq (z : Space Ω) : b.markedAt d hα k.asLp z =
      (⟪T f,J (full b) (b.j-d) (Scan.top b d) z (T f)⟫_ℂ).re :=
    test_entry (hor n) d hα z₀ f k hf z
  change |(∫ z, b.markedAt d hα k.asLp z ∂supply P) - zeroMode b d * ‖k.asLp‖^2| ≤ _
  simp_rw [heq]
  rw [Scan.top_time,hn₂,hn₁] at h₀
  refine h₀.trans ?_
  change b.time * ‖bareDomainOperator 1 f‖ ≤ E at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 2*‖k.asLp‖)) (by positivity : 0 ≤ C*(b.relative d)^2))
  rw [Visit.relative,Real.sq_sqrt (div_nonneg (b.p.r.pos _).le hb.le)]
  unfold Visit.stamp
  exact le_of_eq (by field_simp; ring)

end Critical.Shield.Alarm.OffBall.Source.Mark
