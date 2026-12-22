import Critical.TangentSweepAmount
import Critical.TangentSweepTick
import Critical.TangentSweepFees
import Critical.TangentSweepDiscard

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepSlotInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {k n : ℕ}

theorem sweep_slot (hj : j ≤ s.grid.k) (hl : k ≤ i) (hi' : i < j)
    (hw : Wall s K) (hp : SweepSharp s) (hr : SweepRate s K)
    (hc : s.Account (X₀)) (hA : 8*(2+1+B+1)+2 ≤ A)
    (hv : ‖v‖ ≤ Real.exp (8*A)) (hb : Bound μ 128 (V i) (2*Slice.raw m A))
    (hV : ∀ᵐ z ∂μ, h.Follows z v (fun i => V i z) k j)
    (hk : k < s.grid.k)
    (ht : Bound ((ν₀).restrict (h.safe k)) 32 (h.sweepStart hk v V) (sweepBudget m A))
    {E : Set (ℕ → Ω)} (hE : MeasurableSet E)
    (he : (ν₀).real E ≤ 2*Real.exp (-(6*(sweepDepth m).val)*A))
    (hfull : ∀ z ∉ E, h.SweepFull j n z)
    (hx : A^(2*n+9)*sweepBudget m A +
      sweepRaw m A*Real.exp (-((historyExponent m+256)*A)) ≤ thermalBudget β A v) :
    eLpNorm (h.compressed hi v V) 32 μ ≤ ENNReal.ofReal (thermalBudget β A v) := by
  have ha := s.pos
  have hm := historyExponent_nonneg m
  have hu : (μ).real E ≤ Real.exp (-256*((historyExponent m+256)*A)) :=
    (ENNReal.toReal_mono (measure_ne_top (ν₀) _) (Measure.restrict_le_self _)).trans
      (he.trans (sweep_event_price m (by linarith only [s.large])))
  have hd (z) : ‖h.compressed hi v V z‖ ≤
      ‖smoothCell (stamp_pos s i) (sandwich (c₀) z v.2.1 (V i z))‖ := by
    rw [compressed,Real.norm_of_nonneg (mul_nonneg (s.grid.pos _).le (norm_nonneg _))]
    exact mul_le_of_le_one_left (norm_nonneg _) (s.grid.unit _ hi)
  have hc' : Capped μ 128 (h.compressed hi v V) (sweepRaw m A) := by
    refine ⟨_,(h.sweep_window hi v V (by decide) hc hA hv hb).norm,.of_forall fun z => ?_⟩
    exact (hd z).trans (sweep_smooth _ _)
  have hμ : (μ).restrict Eᶜ ≤ (ν₀).restrict (h.safe k) :=
    Measure.restrict_le_self.trans (Measure.restrict_mono (h.heat_safe (hl.trans hi'.le)) le_rfl)
  have hy := (ht.mono_measure hμ).scale (A^(2*n+9))
  rw [Real.norm_of_nonneg (pow_nonneg ha.le _)] at hy
  have hx' : Capped ((μ).restrict Eᶜ) 32 (h.compressed hi v V) (A^(2*n+9)*sweepBudget m A) := by
    refine ⟨_,hy,?_⟩
    filter_upwards [ae_restrict_mem hE.compl,ae_restrict_of_ae hV] with z hz hz'
    change _ ≤ A^(2*n+9)*h.sweepStart hk v V z
    have hu := h.sweep_amount hi hk z v (V':=fun i => V i z) hw hp hr hj hl hi'.le hz' (hfull z hz)
    exact (hd z).trans hu
  have hh : 0 ≤ (historyExponent m+256)*A := by positivity
  have hd' := Capped.sweep_discard hE hx' hc' hh hu
  exact hd'.trans (ENNReal.ofReal_le_ofReal hx)

end Room
end Gauge
end Critical.Shield.Method.Vary
