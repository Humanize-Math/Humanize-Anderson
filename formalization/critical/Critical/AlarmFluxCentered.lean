import Critical.AlarmFluxPaid
import Critical.AlarmFluxShift

/-! All compact smooth test functions are available here. The
constant in the scaled centered fluctuation bound is independent
of both the test and the earlier stamp. -/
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
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


variable {T C f z₁ c M α : ℝ}

def endpoint (k : RareWeakPDETest) : Endpoint where
  f := k.value
  compact := k.compact
  B := (exists_lipschitzWith_of_rareSmooth_compact k.smooth k.compact).choose
  regular := (exists_lipschitzWith_of_rareSmooth_compact k.smooth k.compact).choose_spec
  t := fun _ => 1
  positive _ := zero_lt_one
  final := 1
  pos := zero_lt_one
  tendsto := tendsto_const_nhds

def unitSize (k : RareWeakPDETest) := Scan.weight (endpoint k) (endpoint k)

theorem zero_test (k : RareWeakPDETest) (h : unitSize k = 0) : k.asLp = 0 := by
  have he : rareWeightedProbeNorm k.value = 0 := (mul_self_eq_zero.mp h)
  have hz := eq_zero_of_rareWeightedProbeNorm_eq_zero ⟨k.value,k.smooth.continuous⟩ k.compact he
  apply Lp.ext
  have hk : k.asLp =ᵐ[volume] k.value := MemLp.coeFn_toLp _
  filter_upwards [hk,Lp.coeFn_zero ℝ 2 (volume : Measure (Coordinates 4))] with x hx h0
  rw [hx,h0]
  change (⟨k.value,k.smooth.continuous⟩ : C(Coordinates 4,ℝ)) x = 0
  rw [hz]
  rfl

def Available (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (a : ∀ n, Scan.Base (v n)) :=
  ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, Entry (a n) T C

def cost (D r : ℝ) (k : RareWeakPDETest) :=
  D*r^2*(1+|Real.log r|)^4*unitSize k

theorem centered (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W φ L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < c) (hf : 0 < f)
    (hp : PointEstimates v f z₁ c) (M : ℝ) (hα : 0 < α) (h₁ : 1/8 ≤ α) (h₂ : α ≤ 1)
    (a : ∀ n, Scan.Base (v n)) (hstart : ∀ j, ∀ᶠ n in atTop, (a n).p ≤ (v n).j-j)
    (hw : Available v a) :
    ∃ D : ℝ, 0 < D ∧ ∀ (j : ℕ) (k : RareWeakPDETest),
      Paid v M (fun n => centeredKernelStatistic (supply P) ((v n).markedAt j hα k.asLp))
        (fun n => cost D ((v n).relative j) k) := by
  obtain ⟨T,hT,ht⟩ := Scan.weighted (m := m) (P := P) hα h₁ h₂
  obtain ⟨C,hC,hc⟩ := hw T (zero_le_one.trans hT)
  obtain ⟨D,hD,hh⟩ := Mark.paid W φ m h hl hb hz₁ hu ha hf (zero_le_one.trans hT) hC M
  refine ⟨D,hD,?_⟩
  intro j k
  let e := endpoint k
  let A := unitSize k
  let Y n := centeredKernelStatistic (supply P) ((v n).markedAt j hα k.asLp)
  have hn : 0 ≤ A := mul_self_nonneg _
  change Paid v M Y (fun n => D*(v n).relative j ^ 2*(1+|Real.log ((v n).relative j)|)^4*A)
  rcases hn.eq_or_lt with he|ha'
  · have hh := zero_test k he.symm
    refine ⟨fun _ => 0,tendsto_const_nhds,Alarm.rate M+1,by linarith,?_⟩
    filter_upwards with n
    have hz (z) : Y n z = 0 := by
      simp [Y,centeredKernelStatistic,hh,Visit.markedAt]
    simp [← he,hz]
  have hprice : Paid v M (fun n z => A⁻¹*Y n z)
      (fun n => D*(v n).relative j ^ 2*(1+|Real.log ((v n).relative j)|)^4) := by
    refine hh hor hlen hp a j _ ?_
    have hper := Visit.period hlen (fun n => (hor n).high)
    filter_upwards [hstart j,hc,
      eventually_compactSupport_subset_rareCenteredOpenCell hper e.compact] with n hj hs he
    obtain ⟨d,hstop,hd⟩ := ht (v n) j e e he he ha'
    refine ⟨hj,hs,d,hstop.ge,?_⟩
    exact measured hα (hor n) hmv j e he d hd
  obtain ⟨u,hu,J,hJ,hpaid⟩ := hprice
  refine ⟨fun n => u n*A,by simpa only [zero_mul] using hu.mul_const A,J,hJ,?_⟩
  filter_upwards [hpaid] with n hn
  refine (measure_mono ?_).trans hn
  intro z hz
  change _ < ‖A⁻¹*Y n z‖
  rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr ha'.le),← div_eq_inv_mul,lt_div_iff₀ ha',add_mul]
  exact hz

end Critical.Shield.Alarm.OffBall.Source.Mark

