import Critical.JointHighCoupled

/-! A deviation bound using only the actual probe estimates
strictly before the current stage. -/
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


open Alarm.OffBall.Source.Scan
set_option maxRecDepth 3400

namespace Journey
variable (a : Journey v W φ L B J rates e K)
    (d : RareWeightedProbeFamily)

theorem centered_price (hm : m.Profiles) (hl : 0 ≤ L+1) (hb : 0 < B)
    (hmv : MovingProbes m) {u : TailRange} (hp : Scan.PointEstimates a.visit u.f u.z u.c)
    {price : ℝ} (hr : price < 4) :
    ∃ D : ℝ, 0 < D ∧ ∀ j R Q i k,
      Look.Paid P v price (fun n => (v n).comparison P j (d.asLp R i) (d.asLp Q k))
        (fun n => bill d (j,R,Q,i,k) D 4 ((v n).relative j)) := by
  obtain ⟨T,hT,ht⟩ := Look.weighted (Ω := Ω) q
  obtain ⟨H,D,N₀,hH,hD,hh⟩ := Scan.tested_path W φ m hm hl hb (lt_min u.top zero_lt_one)
    (min_le_right _ _) u.rate u.strength (zero_le_one.trans hT)
    (show (1:ℝ) ≤ 20 by norm_num) (show (0:ℝ) ≤ 4 by norm_num)
  refine ⟨D,hD,?_⟩
  intro j R Q i k
  let e := a.endpoint d j R i
  let g := a.endpoint d j Q k
  let A := Scan.weight e g
  let Y (n : ℕ) := (v n).comparison P j (d.asLp R i) (d.asLp Q k)
  have hn : 0 ≤ A := mul_nonneg (rareWeightedProbeNorm_nonneg _ (d.compact R i))
    (rareWeightedProbeNorm_nonneg _ (d.compact Q k))
  change Look.Paid P v price Y
    (fun n => D*(v n).relative j ^ 2*(1+|Real.log ((v n).relative j)|)^4*A)
  rcases hn.eq_or_lt with he|ha
  · have hh : d.asLp R i = 0 ∨ d.asLp Q k = 0 :=
      (mul_eq_zero.mp he.symm).imp (Scan.asLp_zero _ _ _) (Scan.asLp_zero _ _ _)
    refine ⟨fun _ => 0,tendsto_const_nhds,4,hr,?_⟩
    filter_upwards with n
    have hz (z) : Y n z = 0 := by
      rcases hh with hh|hh <;>
        simp [Y,comparison,reading,centeredKernelStatistic,hh,smooth,pin,Flux.pair_apply]
    simp [← he,hz]
  have hper := large_period a.valid a.large
  have he := ((Scan.error_limit D).comp a.large).mul_const A
  rw [zero_mul] at he
  refine ⟨_,he,4,hr,?_⟩
  filter_upwards [a.layout j,hp H hH,a.large.eventually_ge_atTop N₀,
    eventually_compactSupport_subset_rareCenteredOpenCell hper e.compact,
    eventually_compactSupport_subset_rareCenteredOpenCell hper g.compact] with n hj hs hN he hg
  let b := v n
  let r := full (a.visit n)
  obtain ⟨p,hstop,hd⟩ := ht b j (a.earlier n j) (a.valid n).level (a.valid n).times.1 e g he hg ha
  have hx : Scan.SmallSegment r b.index (b.prev j) b.firstDate (b.date j) u.f (min u.z 1) u.c H := by
    intro l hl x _ hx z hz
    exact hs l ((Finset.mem_Icc.mp hl).2.trans hj.last) x hx z
      ⟨hz.1,hz.2.trans (min_le_left _ _)⟩
  have hu : b.relative j ≤ 1 := by
    rw [← a.ratio_eq]
    exact (div_le_one (Real.exp_pos _)).mpr (a.radius n j)
  have hc := hh (a.visit n).allowed hN r p hj hstop.ge hx (a.ratio_eq n j).le hu
  have h := (a.centered_law hmv n j hj e g he hg p hd
    (D*OffBall.envelope b.N (b.relative j) 8)).le.trans hc
  rw [← ofReal_measureReal (μ := supply P) (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  rw [neg_mul]
  refine (measureReal_mono ?_).trans h
  intro z hz
  change D*OffBall.envelope b.N (b.relative j) 8 < |A⁻¹*Y n z|
  rw [abs_mul,abs_of_pos (inv_pos.mpr ha),← div_eq_inv_mul,lt_div_iff₀ ha]
  simp only [Set.mem_setOf_eq,Real.norm_eq_abs,Function.comp_apply] at hz
  dsimp only [b]
  exact lt_of_eq_of_lt (by unfold OffBall.envelope Scan.error; ring) hz

end Journey
end PointCut.Look
end Critical.Shield.Method
