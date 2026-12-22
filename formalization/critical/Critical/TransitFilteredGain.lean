import Critical.TransitFilteredCore
import Critical.TransitFilteredScale
import Critical.TransitSparseMarked
import Critical.TransitPointSum

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredGainInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Sparse
local notation "n₀" => (⌊A⌋₊:ℝ)

def Clearance (A C c : ℝ) :=
  ∀ {S : ℝ}, Real.exp (-A/44) ≤ S →
    ceiling A^2*(C*Real.exp (-6*A/25)/S^3) +
      (leakage (⌊A⌋₊:ℝ)*(2*ceiling A+leakage (⌊A⌋₊:ℝ)) +
        4*Real.exp (-((⌊A⌋₊:ℝ)^2)/3200)*ceiling A*(ceiling A+leakage (⌊A⌋₊:ℝ)))*Real.exp (c*A) ≤
      Real.exp (-A/9)/8

theorem clearance (C c : ℝ) : ∀ᶠ A in atTop, Clearance A C c := by
  filter_upwards [late_charge (4*C) (c+1),eventually_ge_atTop (4:ℝ)] with A ha hu S hs
  have he := ha (n:=⌊A⌋₊) (by linarith only [Nat.lt_floor_add_one A]) hs
  have hl : 4*Real.exp (c*A) ≤ Real.exp ((c+1)*A) := by
    rw [add_mul,one_mul,Real.exp_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [hu,Real.add_one_le_exp A])
      (Real.exp_pos _).le
  have hp := mul_le_mul_of_nonneg_left hl (show 0 ≤
      leakage (⌊A⌋₊:ℝ)*(2*ceiling A+leakage ⌊A⌋₊) +
        4*Real.exp (-((⌊A⌋₊:ℝ)^2)/3200)*ceiling A*(ceiling A+leakage ⌊A⌋₊) by
    unfold leakage ceiling; positivity)
  simp only [div_eq_mul_inv] at he hp ⊢
  linarith only [he,hp]

theorem gain (v : Input) (V : ℕ → (ℕ → Ω) → UnitTorusOperator)
    {C c D : ℝ} (hx : -A/88 ≤ x) (hi : i₀ ≤ j₀) (hc : Clearance A C c)
    (hd : D ≤ C*Real.exp (-6*A/25))
    (hf : FilteredCost ((ν₀).restrict (h.safe i₀)) (warm_pos (b₀).positive)
      (fun z => sandwich (b₀) z v.2.1 (V (i₀) z)) (Real.exp (c*A)) (D/(b₀).S^3)) :
    ∃ g : Pulse (Seed.product P) (h.safe (j₀)) 16 (markedAllowance β A v/2/4),
    ∀ᵐ z ∂ν, ∀ {R : Set UnitTorus} {d : ℝ} {U : UnitTorus → UnitTorusL2}, 1 ≤ d →
      (∀ u, ∀ᵐ t ∂(volume : Measure UnitTorus), ‖U u t‖ ≤
        readingCost (warm_pos (b₀).positive) n₀ (ceiling A) (leakage n₀)
          (sandwich (b₀) z v.2.1 (V (i₀) z))) → g.dominates R d z U := by
  have hs : Real.exp (-A/44) ≤ (b₀).S := by
    rw [r.contact_exp h,Real.exp_le_exp]; linarith only [hx]
  have hp := (hf.restrict (Measure.restrict_mono (later_safe h hi) le_rfl)).mono
    le_rfl (div_le_div_of_nonneg_right hd (pow_nonneg (b₀).positive.le 3))
  refine hp.flat (Real.exp_pos _).le (Real.exp_pos _).le ((hc hs).trans ?_)
  have ha : 1 ≤ allowance β A :=
    Real.one_le_exp_iff.mpr (by have := q.beta; have := s.pos; positivity)
  have he : Real.exp (-A/9) ≤ markedAllowance β A v :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (le_mul_of_one_le_left
      (add_nonneg (norm_nonneg _) (Real.exp_pos _).le) ha)
  linarith only [he]

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
