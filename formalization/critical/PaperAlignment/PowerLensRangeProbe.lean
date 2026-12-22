import PaperAlignment.PowerLensGather
noncomputable section
namespace Critical.Tangent.FreeSum.Probe
open PAM4D FixedMass MeasureTheory RealAxis Filter Set Topology
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance lensRangeProbeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 950000
set_option maxRecDepth 3500
set_option Elab.async false

open Metric
open Even
local notation "PT" => UnitTorus × UnitTorus


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  {t δ r a B C : ℝ} (ht : 0 < t) (hδ : 0 < δ)
  {T : Ω → UnitTorusOperator}

include ht in
theorem range_gap (hu : δ < 1/16) : 0 < t/16-δ*t := by
  nlinarith only [ht,mul_lt_mul_of_pos_right hu ht]

theorem range_smear (hu : δ < 1/16) (V : UnitTorusOperator) (p : PT) :
    Reading.report ht V p =
      ∫ q, Reading.shortReport ht hδ V q ∂pair (t/16-δ*t) p := by
  have he := physicalHeatSmoothedKernel_congr_time
    (by positivity : 0 < t/16) (add_pos (range_gap ht hu) (mul_pos hδ ht))
    (by ring) V p.1 p.2
  rcases p with ⟨x,y⟩
  unfold Reading.report Reading.shortReport
  rw [integral_const_mul,he,physicalHeatSmoothedKernel_integral_probeMeasure (range_gap ht hu)]
  rfl

theorem range_monotone (hu : δ < 1/16) (hT : AEStronglyMeasurable T μ) (p : PT)
    (hy : ∀ q : PT, Bound μ 128 (fun z => Reading.shortReport ht hδ (T z) q) B) :
    Bound μ 128 (fun z => Reading.report ht (T z) p) B := by
  let ρ := pair (t/16-δ*t) p
  letI : IsProbabilityMeasure ρ := prob (range_gap ht hu) p
  simp_rw [range_smear ht hδ hu _ p]
  exact mix (F:=fun q z => Reading.shortReport ht hδ (T z) q)
    (joint ht hδ hT ρ) (hy p).pos (.of_forall hy)

theorem range_localized (hu : δ < 1/16) (hT : AEStronglyMeasurable T μ)
    (hr : 0 < r) (htime : t = r^2) (ha : 1 ≤ a) (p : PT)
    (hy : ∀ q : PT, dist p q < a*r/8 →
      Bound μ 128 (fun z => Reading.shortReport ht hδ (T z) q) B)
    (hx : ∀ q : PT, Bound μ 128 (fun z => Reading.shortReport ht hδ (T z) q) C) :
    Bound μ 128 (fun z => Reading.report ht (T z) p)
      (B + 8*Real.exp (-a/64)*C) := by
  let ρ := pair (t/16-δ*t) p
  let U := {q : PT | dist p q < a*r/8}
  letI : IsProbabilityMeasure ρ := prob (range_gap ht hu) p
  have hU : MeasurableSet U :=
    measurableSet_lt (measurable_const.dist measurable_id) measurable_const
  have hi (z : Ω) : Integrable (fun q => Reading.shortReport ht hδ (T z) q) ρ := by
    have hc : Continuous (fun q => Reading.shortReport ht hδ (T z) q) :=
      continuous_const.mul (continuous_physicalHeatSmoothedKernel _ _)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : ρ.real Uᶜ ≤ 8*Real.exp (-a/64) := by
    have hh : Uᶜ = {q : PT | a*r/8 ≤ dist p q} := by ext; simp [U]
    rw [hh]
    exact tail (range_gap ht hu) hr ha ((sub_le_self _ (mul_pos hδ ht).le).trans_eq (by rw [htime])) p
  have h₀ : 0 ≤ B := (hy p (by rw [dist_self];have := zero_lt_one.trans_le ha;positivity)).pos
  simp_rw [range_smear ht hδ hu _ p]
  exact (mix_split (F:=fun q z => Reading.shortReport ht hδ (T z) q)
    (fun ρ _ => joint ht hδ hT ρ) hi h₀ (hx p).pos hU hy hx).mono
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right he (hx p).pos))

end Critical.Tangent.FreeSum.Probe
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensRangeGatherFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

open Even.Pieces Metric
local notation "ell" => M*Real.log N

local notation "ord" => Tangent.Radii.order N A θ j
local notation "C₁" => FreeSum.Cell (ord)
variable {δ : ℝ} (hδ : 0 < δ)


theorem range_peak {K₁ E : ℝ} (hj : j < endIndex)
    (hu : δ < 1/16) (h : d.ShortIncoming hδ hj X C c K₁ H E) :
    d.shortPeak hδ hj X ≠ ⊤ ∧ d.sourcePeak hj X ≤ d.shortPeak hδ hj X := by
  have he : d.shortPeak hδ hj X ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (b:=ENNReal.ofReal (N^C*H)) ?_ ENNReal.ofReal_lt_top)
    exact iSup_le fun p => by simpa only [Nat.cast_ofNat] using (h.size p).upper
  have hy (q : PT) : Bound ν₀ 128 (d.shortEntry hδ hj X q) (d.shortPeak hδ hj X).toReal := by
    refine ⟨ENNReal.toReal_nonneg,(h.size q).measured,?_⟩
    rw [ENNReal.ofReal_toReal he,Nat.cast_ofNat]
    exact le_iSup (fun p => eLpNorm (d.shortEntry hδ hj X p) 128 ν₀) q
  refine ⟨he,iSup_le fun p => ?_⟩
  have hm₀ := Probe.range_monotone (d.site hj.le).positive hδ hu
    (d.current_global_meas hj.le hj.le X) p hy
  have hv := hm₀.upper
  rw [ENNReal.ofReal_toReal he,Nat.cast_ofNat] at hv
  exact hv

theorem range_peak_cost {K₁ E : ℝ} (hj : j < endIndex)
    (hu : δ < 1/16) (h : d.ShortIncoming hδ hj X C c K₁ H E) (g : ℝ) :
    d.propagationCost X j g ≤
      (N^θ)^(1/8:ℝ)*((N^θ)⁻¹*(d.shortPeak hδ hj X).toReal + |d.physicalReadings.b j X|/g) := by
  obtain ⟨hf,he⟩ := d.range_peak hδ hj hu h
  have hs : d.sourcePeak hj X ≠ ⊤ := ne_of_lt (he.trans_lt (lt_top_iff_ne_top.mpr hf))
  have hn := zero_lt_one.trans d.fit.positive
  refine (d.peak_cost hj X hs g).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hf he) (by positivity)) le_rfl) (by positivity)


theorem range_far {K₁ E : ℝ} (hj : j < endIndex)
    (hu : δ < 1/16) (h : d.ShortIncoming hδ hj X C c K₁ H E)
    (hℓ : 1 ≤ M*Real.log N) (hC : 0 ≤ C) (hh : 0 ≤ H)
    (p : PT) (hf : (ell)*rad j < dist p.1 p.2) :
    Bound ν₀ 128 (d.sourceEntry hj X p)
      (cutoffPrice N M (C+8) (min (c/2) (1/64)) K₁ H E) := by
  have he := zero_lt_one.trans_le hℓ
  have hb (q : PT) (hq : dist p q < (ell)*rad j/8) :
      Bound ν₀ 128 (d.shortEntry hδ hj X q) (cutoffPrice N M C (c/2) K₁ H E) := by
    have hg : (ell)/2*rad j < dist q.1 q.2 := by
      rw [div_mul_eq_mul_div]
      exact probe_gap (mul_pos he (d.fit.pos hj.le)) hf hq
    unfold cutoffPrice
    rw [show -(c/2)*(ell) = -c*((ell)/2) by ring]
    exact h.far _ (half_pos he) q hg
  exact (Probe.range_localized (d.site hj.le).positive hδ hu
    (d.current_global_meas hj.le hj.le X) (d.fit.pos hj.le)
    (d.site_time hj.le) hℓ p hb h.size).mono (probe_price d.fit.positive.le hℓ hC hh)


theorem range_refresh {K₁ E : ℝ} (hj : j < endIndex)
    (hu : δ < 1/16) (h : d.ShortIncoming hδ hj X C c K₁ H E)
    (hℓ : 1 ≤ M*Real.log N) (hC : 0 ≤ C) (hc : 0 < c) (hh : 0 ≤ H)
    (t : UnitTorus) (i : C₁) (p : PT) (h₁ : dist p.1 (tile t i) ≤ 3/2*((ell)*rad j)) :
    Bound (Twin.law ν₀ (d.localRead_le hj t i)) 128
      (fun z => d.sourceEntry hj X p z.1 - d.sourceEntry hj X p z.2)
      (2*cutoffPrice N M (C+8) (min (c/2) (1/64)) K₁ H E) := by
  let V := d.current hj.le hj.le X
  let D := fun z : (ℕ → Ω) × (ℕ → Ω) => V z.1 - V z.2
  let μ := Twin.law ν₀ (d.localRead_le hj t i)
  have hL := Twin.first ν₀ (d.localRead_le hj t i)
  have hR := Twin.second ν₀ (d.localRead_le hj t i)
  have hm := d.current_global_meas hj.le hj.le X
  have hmD : AEStronglyMeasurable D μ :=
    (hm.comp_quasiMeasurePreserving hL.quasiMeasurePreserving).sub
      (hm.comp_quasiMeasurePreserving hR.quasiMeasurePreserving)
  have hs (q : PT) : (fun z => Reading.shortReport (d.site hj.le).positive hδ (D z) q) =
      fun z => d.shortEntry hδ hj X q z.1 - d.shortEntry hδ hj X q z.2 := by
    funext z
    simp only [D,V,shortEntry,Reading.shortReport,physicalHeatSmoothedKernel,
      ContinuousLinearMap.sub_apply,inner_sub_right,mul_sub]
  have hy (q : PT) (hq : dist p q < (ell)*rad j/8) :
      Bound μ 128 (fun z => Reading.shortReport (d.site hj.le).positive hδ (D z) q)
        (2*cutoffPrice N M C (c/2) K₁ H E) := by
    rw [hs]
    refine d.short_local_twin hδ hj h hℓ hC hc hh t i q ?_
    have he := mul_pos (zero_lt_one.trans_le hℓ) (d.fit.pos hj.le)
    have hm₀ : dist p.1 q.1 < (ell)*rad j/8 := (le_max_left _ _).trans_lt hq
    rw [dist_comm] at hm₀
    linarith only [h₁,hm₀,he,dist_triangle q.1 p.1 (tile t i)]
  have hx (q : PT) :
      Bound μ 128 (fun z => Reading.shortReport (d.site hj.le).positive hδ (D z) q)
        (2*(N^C*H)) := by
    rw [hs,two_mul]
    exact ((h.size q).lift _ hL).sub ((h.size q).lift _ hR) (by decide)
  have hh' := Probe.range_localized (d.site hj.le).positive hδ hu hmD
    (d.fit.pos hj.le) (d.site_time hj.le) hℓ p hy hx
  have he : (fun z => Reading.report (d.site hj.le).positive (D z) p) =
      fun z => d.sourceEntry hj X p z.1 - d.sourceEntry hj X p z.2 := by
    funext z
    exact Reading.report_sub _ _ _ _
  rw [he] at hh'
  exact hh'.mono (by linarith only [probe_price (E:=E) (K₁:=K₁) (c:=c) d.fit.positive.le hℓ hC hh])

theorem range_reports {K₁ E E₀ : ℝ} (hj : j < endIndex)
    (hu : δ < 1/16) (h : d.ShortIncoming hδ hj X C c K₁ E₀ E)
    (hℓ : 1 ≤ M*Real.log N) (hC : 0 ≤ C) (hc : 0 < c) (he : 0 ≤ E₀)
    (hh : 0 ≤ H)
    (hcost : 2*cutoffPrice N M (C+8) (min (c/2) (1/64)) K₁ E₀ E ≤ N^(-80:ℝ)*H) :
    d.NearReports hj X H ∧ d.TightReports hj X H ∧ d.OffAxis hj X H := by
  have hn := d.fit.positive.le
  let F := cutoffPrice N M (C+8) (min (c/2) (1/64)) K₁ E₀ E
  have hp (e : ℝ) (he : -80 ≤ e) : 2*F ≤ N^e*H :=
    hcost.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn he) hh)
  refine ⟨?_,?_,?_⟩
  · intro _ S t i p h₁ _
    exact ((d.range_refresh hδ hj hu h hℓ hC hc he t i p h₁).capped.mono_measure
      Measure.restrict_le_self).mono (hp (-1/6) (by norm_num))
  · intro _ S t i p h₁ _
    exact (((d.range_refresh hδ hj hu h hℓ hC hc he t i p h₁).limit
      (by decide : 2 ≤ 128)).capped.mono_measure Measure.restrict_le_self).mono (hp (-64) (by norm_num))
  intro p h₁ _ S F'
  have hf := d.range_far hδ hj hu h hℓ hC he p h₁
  refine ⟨?_,?_⟩
  · exact (hf.mono_measure Measure.restrict_le_self).capped.mono
      (by have hw := hp (-15) (by norm_num);unfold F at hw;linarith only [hf.pos,hw])
  exact ((hf.limit (by decide : 2 ≤ 128)).mono_measure Measure.restrict_le_self).capped.mono
    (by linarith only [hf.pos,hcost])


end Board
end Gauge
end Critical.Shield.Method.Vary
end
