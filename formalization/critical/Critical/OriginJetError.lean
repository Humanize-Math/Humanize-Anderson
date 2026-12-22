import Critical.OriginJetMajorant

/-! Quadratic expansion after subtracting the zeroth and first
terms. The high-operator-norm event uses only a deterministic bound
on the screened wave. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
local notation "μ" => (P : Measure Z)

variable {U B X : Z → Op} {L E V M R J : ℝ}

def excess (D : ℝ) (U : Z → Op) (z : Z) :=
  if ‖U z‖ ≤ D then 0 else ‖U z‖

theorem quadratic_price
    (hr : 0 ≤ r) (hd : 0 ≤ D)
    (hu : ∀ z, Outer.Modulation.bracket (Outer.Modulation.shift (-k)) (U z) = 0)
    (hs : ∀ z f g, ⟪U z f,g⟫_ℂ = ⟪f,U z g⟫_ℂ)
    (hb : ShiftTests P B (-k) r V)
    (hx : ShiftTests P X (-k) r L)
    (hf : ShiftTests P (fun z => U z*B z) k r J)
    (hy : ShiftTests P (fun z => X z-B z) k r E)
    (hy' : ShiftTests P (fun z => X z-B z) (-k) r E)
    (he : ∀ z, ‖X z‖ ≤ M) (hcut : Paid P (excess D U) R) :
    Paid P (fun z => (pairDelta k (U z*X z) (X z)).re)
      (4*r^2*(4*(D*E))*E + 2*(4*r^2*J*L) + 4*r^2*J*V + 4*M^2*R) := by
  have ha := Paid.pair (clean hu hy hr hd) hy'
  have hl := (ha.add ((Paid.pair hf hx).mul (show (0:ℝ) ≤ 2 by norm_num))).sub
    (Paid.pair hf hb)
  refine hl.combine (hcut.mul (show 0 ≤ 4*M^2 by positivity)) (.of_forall fun z => ?_)
  by_cases hh : ‖U z‖ ≤ D
  · rw [if_pos hh,← quadratic_delta k (U z) (B z) (X z) (hs z)]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · refine (pair_rough k _ _ (he z)).trans (le_add_of_nonneg_of_le (abs_nonneg _) ?_)
    rw [excess,if_neg hh]
    exact le_abs_self _

def differencePrice (r C E D J L V M R : ℝ) :=
  2*(4*r^2*C*E)+(4*r^2*(4*(D*E))*E + 2*(4*r^2*J*L) + 4*r^2*J*V + 4*M^2*R)

theorem defect_price
    (hr : 0 ≤ r) (hd : 0 ≤ D)
    (hu : ∀ z, Outer.Modulation.bracket (Outer.Modulation.shift (-k)) (U z) = 0)
    (hs : ∀ z f g, ⟪U z f,g⟫_ℂ = ⟪f,U z g⟫_ℂ)
    (hb : ShiftTests P B (-k) r V)
    (hx : ShiftTests P X (-k) r L)
    (hU : ShiftTests P U k r C)
    (hf : ShiftTests P (fun z => U z*B z) k r J)
    (hy : ShiftTests P (fun z => X z-B z) k r E)
    (hy' : ShiftTests P (fun z => X z-B z) (-k) r E)
    (he : ∀ z, ‖X z‖ ≤ M) (hcut : Paid P (excess D U) R) :
    Paid P (fun z => defectDelta k (U z) (B z) (X z))
      (differencePrice r C E D J L V M R) := by
  have h₀ := (Paid.pair hU hy').mul (show (0:ℝ) ≤ 2 by norm_num)
  have h₁ := quadratic_price hr hd hu hs hb hx hf hy hy' he hcut
  refine (h₀.add h₁).mono (.of_forall fun z => ?_)
  rw [defect_delta k (U z) (B z) (X z) (hu z) (hs z)]

end Critical.Shield.Method.Vary.Gauge.Shot
