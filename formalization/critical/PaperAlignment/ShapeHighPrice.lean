import PaperAlignment.ShapeHighTrack
import PaperAlignment.ShapeScanned
import PaperAlignment.ShapeBoot

/-! Common prices for the centered and microscopic terms. The scope
of a visit is kept fixed, while its initial law carries the member of
the segment at the same sequence index. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighPriceN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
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

namespace Voyage
variable (a : Voyage v W χ L B J rates e K)
    (d : RareWeightedProbeFamily)

theorem centered_price {ψ : UnitTorusMollifier} (hχ : OnSegment χ φ ψ) (hm : m.Profiles) (hl : 0 ≤ L+1) (hb : 0 < B)
    (hmv : MovingProbes m) {u : TailRange} (hp : Scan.PointEstimates a.visit u.f u.z u.c)
    {price : ℝ} (hr : price < 4) :
    ∃ D : ℝ, 0 < D ∧ ∀ j R Q i k,
      Look.Paid P v price (fun n => (v n).comparison P j (d.asLp R i) (d.asLp Q k))
        (fun n => bill d (j,R,Q,i,k) D 4 ((v n).relative j)) := by
  obtain ⟨T,hT,ht⟩ := Look.weighted (Ω := Ω) q
  obtain ⟨H,D,N₀,hH,hD,hh⟩ := Scan.segment_tested_path W φ ψ m hm hl hb (lt_min u.top zero_lt_one)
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
  have hper := vary_large_period a.valid a.large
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
  obtain ⟨t,ht',he'⟩ := hχ n
  have ho := a.origin n
  rw [he'] at ho
  have hc := hh ht' (v := a.visit n) ho hN r p hj hstop.ge hx (a.ratio_eq n j).le hu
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

end Voyage
end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighInitialPriceN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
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

namespace Voyage
variable (a : Voyage v W χ L B J rates e K)
    (d : RareWeightedProbeFamily) {M : ℝ}

def correction (n j : ℕ) (f g : EuclideanRealL2) : Space Ω → ℝ :=
  if (v n).Late then 0 else a.first n j f g

theorem input_size :
    ∀ᶠ n in atTop, ∃ c : ℝ, (a.visit n).p.Born W (χ n) (L+1) B c ∧
    (a.visit n).p.i.strength ≤ 2*Real.pi ∧
    |c-1| * (a.visit n).p.i.ε^2 * Real.sqrt (a.visit n).p.i.length ≤ |J| *(2*Real.pi)^2 := by
  filter_upwards [a.large.eventually_ge_atTop 1] with n hn
  obtain ⟨c,hc,h⟩ := (a.valid n).record.born
  let i := (a.visit n).p.i
  have hs := (a.valid n).record.corridor.strength
  refine ⟨c,hc,hs,?_⟩
  have ht : 1 ≤ Real.sqrt i.length := Real.one_le_sqrt.mpr hn
  have ht' := zero_lt_one.trans_le ht
  have h₁ : |c-1| * i.ε^2 ≤ |J| *(i.strength/Real.sqrt i.length)^2 :=
    ((lt_div_iff₀ (sq_pos_of_pos i.positive)).mp h).le.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_right h₁ ht'.le).trans ?_
  rw [div_pow,mul_assoc,div_mul_eq_mul_div,mul_comm (i.strength^2),sq (Real.sqrt i.length),
    mul_div_mul_left _ _ ht'.ne']
  exact mul_le_mul_of_nonneg_left ((div_le_self (sq_nonneg _) ht).trans
    (pow_le_pow_left₀ i.coupling_pos.le hs 2)) (abs_nonneg _)

theorem correction_price {ψ : UnitTorusMollifier} (hχ : OnSegment χ φ ψ) (hm : m.Profiles) (hmv : MovingProbes m)
    (j R Q i k : ℕ) :
    Alarm.Paid a.visit M (fun n => a.correction n j (d.asLp R i) (d.asLp Q k)) (fun _ => 0) := by
  obtain ⟨T,hT,ht⟩ := Look.weighted (Ω := Ω) q
  have hh := (a.valid 0).record.origin.start
  have hsize := a.input_size
  obtain ⟨C,N,hC,hc⟩ := Boot.segment_cellsAt W φ ψ m hm hh.hl hh.hb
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
    have hper := vary_large_period a.valid a.large
    filter_upwards [hsize,a.large.eventually_ge_atTop N,
      eventually_compactSupport_subset_rareCenteredOpenCell hper e.compact,
      eventually_compactSupport_subset_rareCenteredOpenCell hper g.compact] with n hn hN he hg
    intro hl
    obtain ⟨c,hc',hs,hb'⟩ := hn
    obtain ⟨d,hstop,hd⟩ := ht (v n) j (a.earlier n j) (a.valid n).level (a.valid n).times.1
      e g he hg ha
    obtain ⟨t,ht',he'⟩ := hχ n
    have h₀ := hc'
    rw [he'] at h₀
    refine ⟨Boot.testAt (a.visit n) d,
      hc ht' (a.initial_le n) h₀ hN hs hb' d ((a.initial_before n j).trans_eq hstop.symm),?_⟩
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

theorem initial_price {ψ : UnitTorusMollifier} (hχ : OnSegment χ φ ψ) (hm : m.Profiles) (hmv : MovingProbes m)
    (hr : Alarm.rate M < 3) (j R Q i k : ℕ) :
    Alarm.Paid a.visit M (fun n => (v n).initialPart W (χ n) j (d.asLp R i) (d.asLp Q k))
      (fun _ => 0) := by
  let X (n) := a.correction n j (d.asLp R i) (d.asLp Q k)
  let Y (n) := (v n).initialPart W (χ n) j (d.asLp R i) (d.asLp Q k)
  have hx : Alarm.Paid a.visit M X (fun _ => 0) := a.correction_price d hχ hm hmv j R Q i k
  have hy : Alarm.Paid a.visit M (fun n z => Y n z - X n z) (fun _ => 0) := by
    refine ⟨fun _ => 0,tendsto_const_nhds,3,hr,?_⟩
    filter_upwards [a.large.eventually_ge_atTop 2] with n hn
    have hh := (a.origin n).start
    have hsub : {z | 0 + 0 < ‖Y n z-X n z‖} ⊆ changed (χ n) (Seed.copy W 0) B (v n).a.i := by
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

end Voyage
end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighPaymentsN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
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

namespace Voyage
variable (a : Voyage v W χ L B J rates e K)
    (d : RareWeightedProbeFamily)

theorem payments {ψ : UnitTorusMollifier} (hχ : OnSegment χ φ ψ) (hm : m.Profiles) (hmv : MovingProbes m)
    {u : TailRange} (hp : Scan.PointEstimates a.visit u.f u.z u.c)
    {price : ℝ} (hr : price < 3) : a.Changes d price := by
  let M := price/((8/3)*(49/50))
  have he : Alarm.rate M = price := by unfold Alarm.rate M; ring
  rw [← he] at hr ⊢
  have hh := (a.valid 0).record.origin.start
  obtain ⟨D,hD,hpaid⟩ := a.centered_price d hχ hm hh.hl hh.hb hmv hp
    (hr.trans (by norm_num : (3:ℝ) < 4))
  refine ⟨D,4,hD.le,Eventually.of_forall fun j R Q i k => ?_⟩
  let t : RareWeightedTestIndex := (j,R,Q,i,k)
  let f := d.asLp R i
  let g := d.asLp Q k
  let X (n) := (v n).comparison P j f g
  let Y (n) := (v n).initialPart W (χ n) j f g
  let Z (n) (z) := X n z + Y n z
  let cost (n) := bill d t D 4 ((v n).relative j)
  have hx : Alarm.Paid a.visit M X cost := hpaid j R Q i k
  have hy : Alarm.Paid a.visit M Y (fun _ => 0) := a.initial_price d hχ hm hmv hr j R Q i k
  have hz : Alarm.Paid a.visit M Z cost :=
    Scan.paid_sum a.large hx hy (Eventually.of_forall fun _ _ => rfl)
  change Alarm.Paid a.visit M (a.delta d t) cost
  apply Scan.mean_shift hz (a.bias_zero hmv j f g)
  filter_upwards [a.breakdown d j R Q i k,a.earlier_index j] with n hn hi
  intro z
  have hh := hn z
  dsimp only at hh
  rw [← telescope _ _ _ _ _ _ hi] at hh
  unfold t Z X Y f g comparison
  rw [hh]
  ring

end Voyage
end PointCut.Look
end Critical.Shield.Method
end
