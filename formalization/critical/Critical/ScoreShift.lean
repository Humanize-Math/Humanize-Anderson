import Critical.ScoreDelay

/-! Replace the random initial value by the measurement on an earlier
cut. Both increments are measured with exactly the same probe. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000
open ProbabilityTheory Method OffBall.Source Mass
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {b : Visit (law P : Measure (Space Ω)) scope}
  {ω : Space Ω} {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {α : ℝ}

  {T f z₁ c M : ℝ} {a : ∀ n, Scan.Base (v n)}


open Scan

theorem shift_mean (h : b.p.Origin W φ L B) (hmv : MovingProbes m)
    (ha : 0 < α) (hα : 1/8 ≤ α) {i j : ℕ} (hij : i ≤ j) (k : RareWeakPDETest) :
    let A := ∫ z, ‖Force.tensor (I := Fin 1) (supply P) (b.effAt j) (Scan.top b j) z‖
    |∫ z, value ha b i j k z ∂supply P| ≤ Real.exp (2*j)*(b.stamp j*A)*‖k.asLp‖*‖k.asLp‖ := by
  intro A
  let a := α*b.stamp i/b.stamp j
  have ht := b.stamp_pos j
  have ha' : α ≤ a := (le_div_iff₀ ht).mpr (mul_le_mul_of_nonneg_left (stamp_order hij) ha.le)
  have he (z) : value ha b i j k z =
      ⟪b.observedAt j (ha.trans_le ha') z k.asLp,k.asLp⟫_ℝ := by
    rw [Flux.tested h]
    simp only [value,Scan.sample,Flux.input,Visit.heatAt,terminalSmoothing_eq_torusFourierHeat]
    simp only [a,div_mul_cancel₀ _ ht.ne']
  simp_rw [he]
  exact stamp_mean h hmv j (ha.trans_le ha') (hα.trans ha') _ _

theorem scaled_value (h : b.p.Origin W φ L B) (ht : b.time ≤ 1) (ha : 0 < α)
    (i : ℕ) (k : RareWeakPDETest) (z : Space Ω) :
    |b.stamp i / b.time * value ha b i i k z| ≤ fee q α * ‖k.asLp‖ * ‖k.asLp‖ := by
  have hb : 0 < b.time := b.p.r.pos _
  have hn := (b.site.window z).lift_norm k.asLp
  have hf := fee_nonneg q ha
  rw [value,Scan.sample,← mul_assoc,div_mul_cancel₀ _ hb.ne',Flux.input,Flux.pair_apply]
  exact (form_bound h ht ha _ _ _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hn hf) hn (norm_nonneg _) (by positivity))

private theorem scalar {s x y z u v l r c d : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) 
    (hx : |s*(y-x)| ≤ c) (hz : |s*z| ≤ r*d)
    (he : y = l+z+u-v) :
    s*x ≤ c + (|l|+|u|+|v|) + r*d := by
  rw [he] at hx
  have hu (w : ℝ) : s*w ≤ |w| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hs).trans
      (mul_le_of_le_one_left (abs_nonneg _) ht)
  have hm : -(s*v) ≤ |v| := by simpa only [abs_neg,mul_neg] using hu (-v)
  linarith only [hu l,hu u,hm,(abs_le.mp hx).1,(abs_le.mp hz).2]

theorem shift (h : b.p.Origin W φ L B) (ht : b.time ≤ 1) (ha : 0 < α)
    (a : Base b) {i j : ℕ} (hij : i ≤ j) (k : RareWeakPDETest) (z : Space Ω)
    (u : UnitTorusDomain) (hu : (u:UnitTorusL2) = (b.site.window z).view.adjoint k.asLp)
    (he : b.time * ‖bareDomainOperator 1 u‖ ≤ TestingScale.energy k) :
    (b.stamp j/b.time) * ⟪b.observedAt j ha z k.asLp,k.asLp⟫_ℝ ≤
      2 * fee q α * ‖k.asLp‖ * α * TestingScale.energy k * (b.stamp i / b.time) +
        ((|Scan.offset ha a i j k.asLp k.asLp z| + |Scan.offset ha a i i k.asLp k.asLp z|) +
          |∫ z, value ha b i j k z ∂supply P| + |∫ z, value ha b i i k z ∂supply P|) +
        (b.stamp j / b.stamp i)*(fee q α * ‖k.asLp‖ * ‖k.asLp‖) := by
  have hb : 0 < b.time := b.p.r.pos _
  have hr := div_nonneg (b.stamp_pos j).le (b.stamp_pos i).le
  have hs : b.stamp j / b.time ≤ 1 := (div_le_one hb).mpr (stamp_order (Nat.zero_le j))
  change b.stamp j / b.time * _ ≤ _
  rw [Flux.tested h]
  let X := Scan.offset ha a i j k.asLp k.asLp z
  let Y := Scan.offset ha a i i k.asLp k.asLp z
  have hz : |b.stamp j / b.time * value ha b i i k z| ≤
      b.stamp j / b.stamp i * (fee q α * ‖k.asLp‖ * ‖k.asLp‖) := by
    have hh := mul_le_mul_of_nonneg_left (scaled_value h ht ha i k z) hr
    rw [← abs_of_nonneg hr,← abs_mul,← mul_assoc,div_mul_div_cancel₀ (b.stamp_pos i).ne'] at hh
    simpa only [abs_of_nonneg hr] using hh
  refine le_trans (scalar (l := X-Y) (u := ∫ z, value ha b i j k z ∂supply P)
    (v := ∫ z, value ha b i i k z ∂supply P) (div_nonneg (b.stamp_pos j).le hb.le)
    hs (delay h ht ha hij k z u hu he) hz ?_) ?_
  · simp only [X,Y,Scan.offset,centeredKernelStatistic,value]
    ring
  · unfold X Y
    gcongr
    exact abs_sub _ _

end Critical.Shield.Alarm.Selection

