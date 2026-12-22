import Critical.TransitFineSampling
import Critical.TangentSweepSensor

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepBillInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Tangent.Even Slice
open scoped ENNReal
namespace Room
variable (h : s.Room w) {i : ℕ} (hi : i < s.grid.k) (v : Input)
    (V : ℕ → (ℕ → Ω) → UnitTorusOperator)
local notation "c₀" => h.faceContact hi
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "μ" => (Measure.restrict ν₀ (h.safe j))
local notation "t₀" => s.grid.t (i+1)
local notation "X₀" => Real.exp (2*A)
local notation "n₀" => (⌊A⌋₊:ℝ)


def sweepRaw (m : Method q.setup) (A : ℝ) :=
  (((Real.exp (2*A))^3)^14*(1+2*Slice.raw m A))

def sweepBudget (m : Method q.setup) (A : ℝ) :=
  (Real.exp (2*A))^3 * (Real.exp (-(heatReserve m)*A)*(Real.exp (8*A)+2*Slice.raw m A)) +
    ((1+6/β)^2*(Real.exp (-A/6)/4) + 3*leak (⌊A⌋₊:ℝ)*sweepRaw m A)

private theorem sweep_fixed {p : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    Bound ((ν₀).restrict (h.safe j)) p (fun _ => x) x :=
  (Bound.constant (Real.norm_of_nonneg hx).le).mono_measure Measure.restrict_le_self

private theorem sweep_scale {Z : Type} [MeasurableSpace Z] {ρ : Measure Z}
    {f : Z → ℝ} {a L : ℝ} (ha : 0 ≤ a) (hf : Bound ρ 32 f L) :
    Bound ρ 32 (fun z => a*f z) (a*L) := by
  simpa only [smul_eq_mul,Real.norm_of_nonneg ha] using hf.scale a

theorem sweep_window {p : ℕ} (hp : p ≠ 0) (hc : s.Account (X₀)) (hA : 8*(2+1+B+1)+2 ≤ A)
    (hv : ‖v‖ ≤ Real.exp (8*A)) (hw : Bound μ p (V i) (2*Slice.raw m A)) :
    Bound μ p (fun z => sandwich (c₀) z v.2.1 (V i z)) (sweepRaw m A) := by
  let T z := sandwich (c₀) z v.2.1 (V i z)
  have hm : AEStronglyMeasurable T μ := by
    have hb : StronglyMeasurable (c₀).b.V := by
      have hh := s.potential_meas i w
      rw [funext (h.potential i)] at hh
      exact hh
    have hg := green_meas (c₀) hb
    have hh := insertion_meas (c₀) hb v.2.1
    exact (hg.aestronglyMeasurable.mul
      (hh.aestronglyMeasurable.add (hw.measured.mul hg.aestronglyMeasurable))).const_smul
        ((-((c₀).base^2)⁻¹ : ℝ):ℂ)

  have hh := (sweep_fixed h (j:=j) zero_le_one).add hw.norm hp
  refine hh.weighted (by positivity) hm (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖V i z‖)]
  simpa only [add_zero,norm_zero] using h.window_bound hi hc hA hv z (V i z) 0

def sweepStart (z : ℕ → Ω) :=
  sweepResidue m A v (V i z)/t₀ + h.sweepMass hi z v (V i z)

theorem sweep_bill (hc : s.Account (X₀)) (hA : 8*(2+1+B+1)+2 ≤ A)
    (hv : ‖v‖ ≤ Real.exp (8*A)) (hw : Bound μ 32 (V i) (2*Slice.raw m A))
    (hf : Bound μ 32 (fun z => ‖smoothCell (stamp_pos s i)
      (sandwich (c₀) z v.2.1 (V i z))‖) ((1+6/β)^2*(Real.exp (-A/6)/4))) :
    Bound μ 32 (h.sweepStart hi v V) (sweepBudget m A) := by
  have he := h.sweep_window hi v V (by decide) hc hA hv hw
  have hh := (sweep_fixed h (j:=j) (norm_nonneg (kinetic v.2.1))).add hw.norm (by decide)
  have hk : ‖kinetic v.2.1‖ ≤ Real.exp (8*A) :=
    ((norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
      ((norm_fst_le v.2).trans (norm_snd_le v)))).trans hv
  have hr := sweep_scale (Real.exp_pos (-(heatReserve m)*A)).le (hh.mono (add_le_add hk le_rfl))
  have hs := (sweep_scale (one_div_nonneg.mpr (s.grid.pos (i+1)).le) hr).mono
    (mul_le_mul_of_nonneg_right ((one_div_le_one_div_of_le s.startTime_pos
      (s.grid.first _ hi)).trans hc.start) hr.pos)
  have hx := sweep_scale (show 0 ≤ 3*leak n₀ by unfold leak; positivity) he.norm
  have hy := hs.add (hf.add hx (by decide)) (by decide)
  unfold sweepStart sweepBudget sweepMass sweepResidue
  simpa only [one_div,div_eq_inv_mul,mul_one] using hy

end Room
end Gauge
end Critical.Shield.Method.Vary
