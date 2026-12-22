import Critical.JointScanChanges
import Critical.AlarmIncrementPaid

/-! Initial-layer convention for the microscopic reading. The raw
increment is the sum of an ordinary change, a centered microscopic
correction and the mean of the final reading. -/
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


theorem paid_sum {X Y Z : ℕ → Space Ω → ℝ} {a : ℕ → ℝ}
    (hlen : Tendsto (length v) atTop atTop)
    (hx : Paid v M X a) (hy : Paid v M Y (fun _ => 0))
    (h : ∀ᶠ n in atTop, ∀ z, Z n z = X n z + Y n z) : Paid v M Z a := by
  obtain ⟨e,he,J,hJ,hx⟩ := hx
  obtain ⟨d,hd,K,hK,hy⟩ := hy
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min hJ hK)
  refine ⟨fun n => e n + d n,by simpa only [add_zero] using he.add hd,c,hc,?_⟩
  filter_upwards [h,hx,hy,hlen.eventually_ge_atTop 0,
    hlen.eventually (eventually_poly_mul_exp_neg_le_exp (C:=2) (p:=0) hc')] with n hn hs ht hl hp
  have hh (t : ℝ) (ht : min J K ≤ t) :
      Real.exp (-t*length v n) ≤ Real.exp (-(min J K*length v n)) := by
    rw [neg_mul]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ht hl))
  rw [Real.rpow_zero,mul_one,two_mul] at hp
  have hz := (add_le_add (hh J (min_le_left _ _)) (hh K (min_le_right _ _))).trans hp
  refine le_trans ?_ ((add_le_add hs ht).trans ?_)
  · refine (measure_mono ?_).trans (measure_union_le _ _)
    intro z hz
    change a n + (e n + d n) < ‖Z n z‖ at hz
    rw [hn z,← add_assoc] at hz
    change a n + e n < ‖X n z‖ ∨ 0 + d n < ‖Y n z‖
    rw [zero_add]
    by_contra! hle
    exact (hz.trans_le ((norm_add_le _ _).trans (add_le_add hle.1 hle.2))).false
  · rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (by simpa only [neg_mul] using hz)

def raw (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (b : Visit (law P : Measure (Space Ω)) scope) (z : Space Ω) :=
  torusMultiplication (rawPotential b.p.i.strength b.p.i.ε
    (Resampling.field φ (Seed.copy W 0) b.p.i z))

def initial (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hα : 0 < α) (b : Visit (law P : Measure (Space Ω)) scope)
    (j : ℕ) (e g : EuclideanRealL2) (z : Space Ω) :=
  centeredKernelStatistic (supply P)
    (sample hα b j e g ((full b).field 0 ((full b).logRadius 0))) z -
      sample hα b j e g (raw W φ b) z

def InitialPrice (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (v : ℕ → Visit (law P : Measure (Space Ω)) scope)
    (M : ℝ) (a : RareWeightedProbeFamily) (hα : 0 < α) : Prop :=
  ∀ᶠ j in atTop, ∀ R Q i k,
    Paid v M (fun n => initial W φ hα (v n) j (a.asLp R i) (a.asLp Q k)) (fun _ => 0)

theorem raw_changes (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W φ L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < c) (hf : 0 < f)
    (hp : PointEstimates v f z₁ c) (M : ℝ)
    (hmic : ∀ n, (v n).site.microscopic) (t : Timing v) (a : RareWeightedProbeFamily)
    (hα : 0 < α) (h₁ : 1/8 ≤ α) (h₂ : α ≤ 1/4) (hm : Vanishing v a hα)
    (hr : InitialPrice W φ v M a hα) :
    let b := Flux.early t a hα h₂
    Changes v M a hα (siteRaw W φ v b.left b.right) := by
  intro b
  obtain ⟨D,hD,hh⟩ := centered_price h hl hb hor hlen hmv hz₁ hu ha hf hp M b h₁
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
