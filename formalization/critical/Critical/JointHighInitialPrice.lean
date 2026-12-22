import Critical.JointHighInitialTail
import Critical.AlarmWideRecord
import Critical.JointScanInitial

/-! No assumption on the initial discrepancy is needed. The
microscopic term is estimated under the same translation as the
comparison term. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


open Alarm.OffBall.Source.Scan Classical
set_option maxRecDepth 3400

namespace Journey
variable (a : Journey v W φ L B J rates e K)
    (d : RareWeightedProbeFamily) {M : ℝ}

def correction (n j : ℕ) (f g : EuclideanRealL2) : Space Ω → ℝ :=
  if (v n).Late then 0 else a.first n j f g

theorem correction_price (hm : m.Profiles) (hmv : MovingProbes m)
    (j R Q i k : ℕ) :
    Alarm.Paid a.visit M (fun n => a.correction n j (d.asLp R i) (d.asLp Q k)) (fun _ => 0) := by
  obtain ⟨T,hT,ht⟩ := Look.weighted (Ω := Ω) q
  have hh := (a.valid 0).record.origin.start
  have hsize : Boot.Size W φ (L+1) B (|J| *(2*Real.pi)^2) a.visit :=
    WideRecord.size a.large (fun n => (a.valid n).record.wide)
  obtain ⟨C,N,hC,hc⟩ := Boot.cellsAt W φ m hm hh.hl hh.hb
    (by positivity : 0 ≤ |J| *(2*Real.pi)^2) (zero_le_one.trans hT)
  let e := a.endpoint d j R i
  let g := a.endpoint d j Q k
  let A := Scan.weight e g
  let Y (n : ℕ) := a.correction n j (d.asLp R i) (d.asLp Q k)
  have hn : 0 ≤ A := mul_nonneg (rareWeightedProbeNorm_nonneg _ (d.compact R i))
    (rareWeightedProbeNorm_nonneg _ (d.compact Q k))
  change Alarm.Paid a.visit M Y (fun _ => 0)
  rcases hn.eq_or_lt with he|ha
  · have hh : d.asLp R i = 0 ∨ d.asLp Q k = 0 :=
      (mul_eq_zero.mp he.symm).imp (Scan.asLp_zero _ _ _) (Scan.asLp_zero _ _ _)
    refine ⟨fun _ => 0,tendsto_const_nhds,Alarm.rate M+1,by linarith,?_⟩
    filter_upwards with n
    have hz (z) : Y n z = 0 := by
      by_cases hl : (v n).Late
      · simp [Y,correction,hl]
      rcases hh with hh|hh <;>
        simp [Y,correction,hl,first,centeredKernelStatistic,hh,smooth,pin,Flux.pair_apply]
    simp [hz]
  have hprice : Alarm.Paid a.visit M (fun n z => A⁻¹*Y n z) (fun _ => 0) := by
    refine a.first_paid hC (fun n hl z => by simp [Y,correction,hl]) ?_
    have hper := large_period a.valid a.large
    filter_upwards [hsize,a.large.eventually_ge_atTop N,
      eventually_compactSupport_subset_rareCenteredOpenCell hper e.compact,
      eventually_compactSupport_subset_rareCenteredOpenCell hper g.compact] with n hn hN he hg
    intro hl
    obtain ⟨c,hc',hs,hb'⟩ := hn
    obtain ⟨d,hstop,hd⟩ := ht (v n) j (a.earlier n j) (a.valid n).level (a.valid n).times.1
      e g he hg ha
    refine ⟨Boot.testAt (a.visit n) d,
      hc (a.initial_le n) hc' hN hs hb' d ((a.initial_before n j).trans_eq hstop.symm),?_⟩
    simp only [Y,correction,if_neg hl]
    exact a.first_law hmv n j hc' e g he hg d hd
  obtain ⟨u,hu,J,hJ,hpaid⟩ := hprice
  refine ⟨fun n => u n*A,by simpa only [zero_mul] using hu.mul_const A,J,hJ,?_⟩
  filter_upwards [hpaid] with n hn
  refine (measure_mono ?_).trans hn
  intro z hz
  change _ < ‖A⁻¹*Y n z‖
  rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),← div_eq_inv_mul,lt_div_iff₀ ha,
    zero_add]
  simpa only [zero_add] using hz

theorem initial_price (hm : m.Profiles) (hmv : MovingProbes m)
    (hr : Alarm.rate M < 3) (j R Q i k : ℕ) :
    Alarm.Paid a.visit M (fun n => (v n).initialPart W φ j (d.asLp R i) (d.asLp Q k))
      (fun _ => 0) := by
  let X (n) := a.correction n j (d.asLp R i) (d.asLp Q k)
  let Y (n) := (v n).initialPart W φ j (d.asLp R i) (d.asLp Q k)
  have hx : Alarm.Paid a.visit M X (fun _ => 0) := a.correction_price d hm hmv j R Q i k
  have hy : Alarm.Paid a.visit M (fun n z => Y n z - X n z) (fun _ => 0) := by
    refine ⟨fun _ => 0,tendsto_const_nhds,3,hr,?_⟩
    filter_upwards [a.large.eventually_ge_atTop 2] with n hn
    have hh := (a.visit n).allowed.start
    have hsub : {z | 0 + 0 < ‖Y n z-X n z‖} ⊆ changed φ (Seed.copy W 0) B (v n).a.i := by
      intro z hz
      by_contra ht
      have he : Y n z = X n z := by
        by_cases hl : (v n).Late
        · simp only [Y,X,correction,if_pos hl,Pi.zero_apply,initial_late _ hl]
        simp only [X,correction,if_neg hl]
        exact a.first_eq n j hn hl _ _ z ht
      change 0+0 < ‖Y n z-X n z‖ at hz
      simp [he] at hz
    rw [← ofReal_measureReal (μ := (law P : Measure (Space Ω))) (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    refine (measureReal_mono hsub).trans (hh.price.trans (Real.exp_le_exp.mpr ?_))
    change -180 * (a.visit n).p.N ≤ -3*(a.visit n).p.i.length
    linarith only [hh.high,(a.visit n).p.i.length_pos]
  exact Scan.paid_sum (Z := Y) a.large hx hy (Eventually.of_forall fun n z => by ring)

end Journey
end PointCut.Look
end Critical.Shield.Method
