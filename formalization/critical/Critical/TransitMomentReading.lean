import Critical.TransitMomentPrice
import Critical.TransitHeatFarRaw

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMomentReadingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


open Trajectory (direction)
open Tangent
variable [StandardBorelSpace Ω] [Nonempty Ω]

def Weighted (v : State) : Prop :=
  |p.signed h (direction v)| + 5*Real.exp (-A) ≤ Real.exp (-(β/30)*A)/2 ∧
  p.Physical h (direction v) (Real.exp (-(β/30)*A)/2)

theorem thermal_estimate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (hu : β ≤ 1/100000000)
    (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2)) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {y : ℝ} (p : s.Shot y)
      (h : s.Room w), A ≤ -w.1 → -A/100 ≤ y → y ≤ -β*A →
      (∀ᶠ u in 𝓝 w, s.Room u) → h.Exclusion (s.grid.firstFace y) (crudePrice m) →
      ∀ {v : State} {d : ℝ}, ‖kinetic v‖ ≤ A^2 → d ≤ Real.exp (-A/9) →
        p.StripMotions h v (Rate (direction v) A d y) → p.Weighted h v := by
  obtain ⟨C,hC,hc'⟩ := input_uniform Ω β q.beta
  obtain ⟨T,ht⟩ := hc
  filter_upwards [slot_moment W φ m B,observe_price C q.beta hu,
    eventually_ge_atTop T,eventually_ge_atTop |q.setup.loss.K|,
    eventually_ge_atTop (3/β)] with A hm ha hT hk h₀
  intro s w y p h hw hx hy hW he v d hv hd hstep
  have h₁ : y ≤ -3 := by linarith only [hy,(div_le_iff₀ q.beta).mp h₀]
  have hs : (ν₀).real (h.safe (s.grid.firstFace y))ᶜ ≤ Real.exp (-(crudePrice m+2)*A) := by
    refine h.safe_price p.bound hk ?_ he
    have hl : h.data.i.length = -w.1 := record_length h.pos w.2.1
    have hh := ht h.data.i (hT.trans (hw.trans hl.ge)) h.data.size.strength
    refine hh.trans (Real.exp_le_exp.mpr ?_)
    rw [show crudePrice m+2+1 = crudePrice m+3 by ring]
    exact mul_le_mul_of_nonpos_left (hw.trans hl.ge)
      (by linarith only [crudePrice_ge m,abs_nonneg m.badRate])
  have ht' : radiusTime y ≤ 1 := by
    rw [← p.scan_time h,p.contact_exp h]
    exact Real.exp_le_one_iff.mpr (by linarith only [h₁])
  obtain ⟨hprice,hprice'⟩ := ha hx hy hv hd
  obtain ⟨U,hA,hth,hk⟩ := hstep
  have hmean := p.local_mean h hW hs hA hC (hc' p h h₁) hk
  have hmeas : Measurable (fun z => |p.centeredProbe w z|) :=
    ((p.mode_meas 0 w).sub measurable_const).abs
  have he' := p.thermal_local h hW ht' hs hth hk
    (one_le_pow₀ (n:=27) (by linarith only [s.large] : 1 ≤ A)) hmeas.aestronglyMeasurable
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hm p h hw hx h₁))
  exact ⟨by linarith only [hmean,hprice],fun k hv => (he'.field k hv).trans hprice',
    he'.mixed.trans hprice'⟩

end Gauge.Shot
end Critical.Shield.Method.Vary
