import Critical.ContactEighthScalar
import Critical.ContactLocalScan

/-! Express the scalar cap on the physical supply alone.
The same strict inequality is used at both faces of a correction. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm


variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ)

open Topology RealAxis.HeatSymbol



open Alarm.Mass

def heightAt {β : ℝ} {s : Setup β} {m : Method s} (a : Course (Space Ω) m)
    (P : ProbabilityMeasure Ω) (j : ℕ) (t : ℝ) :=
  radiusTime t * ∫ z, Alarm.Kernel.constant (courseField a j t) z ∂supply P

def priorSafe {β : ℝ} {s : Setup β} {m : Method s} (a : Course (Space Ω) m)
    (P : ProbabilityMeasure Ω) (j : ℕ) :=
  ∀ i < j, a.trusted (law P : Measure (Space Ω)) i

def withinCap {β : ℝ} {s : Setup β} {m : Method s} (a : Course (Space Ω) m)
    (P : ProbabilityMeasure Ω) (A : ℝ) (j : ℕ) :=
  a.r.Below (heightAt a P) A j

def nearCap {β : ℝ} {s : Setup β} {m : Method s} (a : Course (Space Ω) m)
    (P : ProbabilityMeasure Ω) (A g : ℝ) (j : ℕ) (t : ℝ) :=
  withinCap a P A j ∧ (∀ y ∈ a.r.arc j, y < t → |heightAt a P j y| < A) ∧
    |heightAt a P j t| ≤ A + g^2

include ht hp hd in
theorem below_supply (x A : ℝ) {j : ℕ} (hj : j ≤ r.k+1)
    (hb : r.Below (m.track W φ q p r h) A j) :
    let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
      h.good.2.1.1 r
    withinCap a P A j := by
  intro a i hi t he
  have hh := hb i hi t he
  rw [m.track_supply W φ q p r h ht hp hd x (show i ≤ r.k by omega) he] at hh
  exact hh

include ht hp hd in
theorem near_supply (x A : ℝ) {j : ℕ} (hj : j ≤ r.k) {t : ℝ} (he : t ∈ r.arc j)
    (hb : r.Below (m.track W φ q p r h) A j)
    (hy : ∀ y ∈ r.arc j, y < t → |m.track W φ q p r h j y| < A)
    (hf : |m.track W φ q p r h j t| ≤ A + p.g^2) :
    let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
      h.good.2.1.1 r
    nearCap a P A p.g j t := by
  intro a
  refine ⟨m.below_supply W φ q p r h ht hp hd x A (hj.trans (Nat.le_succ _)) hb,?_,?_⟩
  · intro y hi h₁
    have hh := hy y hi h₁
    rw [m.track_supply W φ q p r h ht hp hd x hj hi] at hh
    exact hh
  · rw [m.track_supply W φ q p r h ht hp hd x hj he] at hf
    exact hf

end Critical.Shield.Method
