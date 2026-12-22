import Critical.TransitFinePrices
import Critical.TransitFineHistory
import Critical.TransitHeatCrude

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFineTermsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def compressed (z : ℕ → Ω) :=
  t₀*‖smoothCell (stamp_pos s i) (sandwich (c₀) z v.2.1 (V i z))‖

private theorem fixed {x : ℝ} (hx : 0 ≤ x) :
    Bound ((ν₀).restrict (h.safe j)) 32 (fun _ => x) x :=
  (Bound.constant (Real.norm_of_nonneg hx).le).mono_measure Measure.restrict_le_self

private theorem factor {Z : Type} [MeasurableSpace Z] {ρ : Measure Z}
    {f : Z → ℝ} {a L : ℝ} (ha : 0 ≤ a) (hf : Bound ρ 32 f L) :
    Bound ρ 32 (fun z => a*f z) (a*L) := by
  simpa only [smul_eq_mul,Real.norm_of_nonneg ha] using hf.scale a

theorem bill_price (hc : s.Account (X₀)) (hA : 8*(2+1+B+1)+2 ≤ A)
    (hv : ‖v‖ ≤ Real.exp (8*A)) (hw : Bound μ 32 (V i) (2*Slice.raw m A))
    (ht : eLpNorm (h.compressed hi v V) 32 μ ≤ ENNReal.ofReal (thermalBudget β A v)) :
    Bound μ 32 (fun z => h.initialBill hi z v (fun j => V j z) K) (Slice.charge m A K v) := by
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
  have he : Bound μ 32 T (((X₀)^3)^14*(1+2*Slice.raw m A)) := by
    have hh := (fixed h (j:=j) zero_le_one).add hw.norm (by decide)
    refine hh.weighted (by positivity) hm (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖V i z‖)]
    simpa only [T,add_zero,norm_zero] using h.window_bound hi hc hA hv z (V i z) 0
  have hh : Bound μ 32 (h.compressed hi v V) (thermalBudget β A v) := by
    have hu : Continuous (fun X => t₀*‖smoothCell (stamp_pos s i) X‖) := by
      unfold smoothCell
      fun_prop
    exact ⟨by unfold thermalBudget; positivity,hu.comp_aestronglyMeasurable hm,by
      simpa only [Nat.cast_ofNat] using ht⟩
  have h₀ := (fixed h (j:=j) (norm_nonneg (kinetic v.2.1))).add hw.norm (by decide)
  have h₁ := (factor (Real.exp_pos (-(heatReserve m)*A)).le h₀).add
    (fixed h (j:=j) (show 0 ≤ 128*‖kinetic v.2.1‖*K^2/β^2 by positivity)) (by decide)
  have h₂ : Bound μ 32 (fun z => t₀*(3*leak n₀*‖T z‖))
      (3*leak n₀*(((X₀)^3)^14*(1+2*Slice.raw m A))) := by
    have ht₀ := s.grid.pos (i+1)
    have h₃ := factor (show 0 ≤ 3*leak n₀ by unfold leak; positivity) he.norm
    exact (factor ht₀.le h₃).mono (mul_le_of_le_one_left h₃.pos (s.grid.unit _ hi))
  have h₃ := h₁.add (factor (sq_nonneg (scaleCost q K)) (hh.add h₂ (by decide))) (by decide)
  simpa only [initialBill,inputSize,Slice.charge,compressionCost,compressed,T,
    mul_add (s.grid.t (i+1))] using h₃

end Room

end Gauge
end Critical.Shield.Method.Vary
