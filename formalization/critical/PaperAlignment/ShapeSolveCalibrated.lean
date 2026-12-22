import PaperAlignment.ShapeSolveAvailable
import PaperAlignment.ShapeSolveStationary
import PaperAlignment.ShapeDriftCloud
import Critical.TangentThermalSeedPrices
import Critical.TransitPulseResult

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance solveCertifiedBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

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

namespace Board

open Alarm.OffBall
open Tangent.Radii Shot
variable [StandardBorelSpace Ω] [Nonempty Ω]
local instance solveCertifiedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveCertifiedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

theorem shape_calibrated_all (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hc : SegmentClipping W φ ψ 64 B)
    (hc' : SegmentClipping W φ ψ ((crudePrice m+2)+10) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (ShapeGauges W φ ψ m B M))
    (J : ℝ) :
    ∀ᶠ R in atTop, ∀ᶠ A in atTop,
    ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Icc (0:ℝ) 1} {x : State} {τ M : ℝ}
      (b : Board (F.pinned r₀) (-A,x,0) A τ M), (-A,x,0) ∈ Plate β J A →
      Through ((F.pinned r₀).rolling A x) P (-A/100) (2*R) →
      x.2.1^2 * A ≤ 64 → b.SafeCost → b.Pulses → b.Certified := by
  have hH : 0 ≤ crudePrice m + 2 := by
    have hh₀ : 108+2*historyExponent m ≤ crudePrice m := le_max_right _ _
    linarith only [hh₀,historyExponent_nonneg m]
  have hβ := q.beta
  have hm : ∀ᶠ w : ℝ in 𝓝[>] 0, 24*w ≤ 1/2 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/48))] with w hw
    change w < 1/48 at hw
    linarith only [hw]
  filter_upwards [Reset.segment_available W φ ψ m hB d hc hT hh hδ hu hg (2*J),
    shape_cloud W φ ψ m hB d hc' hH hT hh hδ hu,eventually_gt_atTop (0:ℝ)] with R hav hcl hR
  obtain ⟨M,hM⟩ := eventually_atTop.mp hav
  obtain ⟨n,_,hn⟩ := hcl J
  obtain ⟨f,hf⟩ := Room.shape_uniform_limit W m B d.profiles n (by positivity : 0 < β/4)
  have h₇ := scale_charge q (by linarith only [hu]) Reset.heat_rms.choose_spec.1
  filter_upwards [hn f,hf,h₇,Room.shape_cloud_budget W φ ψ m B,eventually_ge_atTop M,
    Method.meshes hm q.setup,eventually_ge_atTop (2:ℝ),eventually_ge_atTop (2560*R)]
    with A ha hb hl ht he ht₀ hu₀ hL F r₀ x τ M b hp hs hq hsafe hP i hi
  let s := F.pinned r₀
  let w : Input := (-A,x,0)
  let p := s.scheduled b.fit b.small hi
  let y := Real.log (Tangent.Radii.radius A A τ i)
  let h := b.room.self_of_nhds
  let j := level s A τ i
  let H := h.cloud j n f
  have hy : y ≤ -A/100 := b.radius_upper hi
  have hA := s.pos
  have h₈ : -w.1 ≤ 2*A := by change - -A ≤ _;linarith
  have h₉ : -A/100 < -β*(-w.1) := by
    linarith only [hA,mul_le_mul_of_nonneg_right hu hA.le,mul_le_mul_of_nonneg_left h₈ hβ.le]
  have h₀ : 1 ≤ A := by linarith only [hu₀]
  have h₁ := (Real.exp_pos _).le.trans (h.annular_coupling h₀)
  have he' : A/2 ≤ -w.1 := by change A/2 ≤ - -A;linarith
  have ht' : Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) := by
    change Through (s.rolling (- -A) x) P (-A/100) (2*R)
    rwa [neg_neg]
  have hz₀ : h.Activation j (Real.exp (-β*A)) := fun l hl u =>
    (hP hi l hl u).trans (Real.exp_le_exp.mpr
      (by linarith only [hA,mul_le_mul_of_nonneg_right hu hA.le]))
  have hz₁ : ∀ z ∉ H, h.Rated z j (Real.exp (β/4*A)*w.2.1.2.1) := by
    intro z hZ
    have ht : Cloud.CompactPast s.grid (fun l => h.mask l z) j n f A := by
      exact not_not.mp hZ
    exact hb h z p.bound ht
  have hs₀ : Through (s.rolling (-w.1) w.2.1) P y (2*R) := fun i hi t hu hq =>
    ht' i hi t hu (hq.trans hy)
  have hresp (l : ℕ) (hl : l < j) :=
    h.heat_rms_raw p.bound p.arc hp hs₀ (by linarith only [hR] : 5*(2*R) < 5*(3*R))
      (hy.trans_lt h₉) (fun u hu => hM u (he.trans hu) r₀.property) hl
      (ht₀ s.grid l (hl.trans_le p.bound))
  have hs₁ : (h.contact p.bound p.arc).S ≤ 1 :=
    under (hy.trans (by linarith only [hA]))
  have hfl : (1:ℝ) ≤ ⌊A⌋₊ := by linarith only [Nat.lt_floor_add_one A,hu₀]
  have ht₁ (l : ℕ) (hl : l < j) : s.grid.t (l+1)/(⌊A⌋₊:ℝ)^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < (⌊A⌋₊:ℝ)^2),one_mul]
    exact (s.grid.unit _ (hl.trans_le p.bound)).trans (one_le_pow₀ hfl)
  have hcharge := p.feedback_bill h hs₁ (mul_nonneg (Real.exp_pos _).le h₁)
    le_rfl (h.measurable_scatter j n f) hz₀ hz₁ (fun l hl => hresp l hl (ht₁ l hl))
  have hcost : b.feedbackCost hi ≤ w.2.1.2.1/8 := by
    refine hcharge.trans ((add_le_add (hl h₁ h₈ ((Nat.cast_le.mpr p.bound).trans s.grid.count))
      (ht (r:=r₀) h he' _ p.bound H (ha b hp hs hi))).trans_eq ?_)
    ring
  have hbb := ht (r:=r₀) h he' _ p.bound _ (hsafe _ hi)
  have hcap := p.scalar_cap h hp.1 hR.le hL hq (zero_lt_one.trans b.fit.positive) ht' hy
  have hD := p.calibrated h hs₁ le_rfl hcap hcost
    (hbb.trans (by linarith only [h₁]))
  refine ⟨p.denominator_eq h ?_,hD⟩
  exact ((h.annular_weight (b.fit.positive.le.trans b.fit.low)).trans hD.1).trans
    (neg_le_abs _)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
