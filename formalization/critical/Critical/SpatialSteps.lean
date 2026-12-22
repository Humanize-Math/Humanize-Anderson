import Critical.SpatialEnvelope

/-! Scale by scale exceptional charges, with the set of exceptional
scales allowed to depend on the center. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {m : ℕ} {s τ β M A d H ε C : ℝ}

variable {a b : ℕ → ℝ} {D J R : ℝ} {F : ℕ → UnitTorus → ℂ}
  {p : ℕ → UnitTorus → ℝ}

def Active (a : ℕ → ℝ) (p : ℕ → UnitTorus → ℝ) (d R : ℝ) (x : UnitTorus) (j : ℕ) :=
  ∃ y, a j * dist x y ≤ R ∧ Real.exp d - 1 < p j y

open Classical in
def red (m : ℕ) (a : ℕ → ℝ) (p : ℕ → UnitTorus → ℝ) (d R : ℝ) (x : UnitTorus) :=
  (Finset.range m).filter (Active a p d R x)

def U (a b : ℕ → ℝ) (F : ℕ → UnitTorus → ℂ) (j : ℕ) :=
  envelope (a j) (b j) (F j)

structure Steps (a b : ℕ → ℝ) (F : ℕ → UnitTorus → ℂ) (p : ℕ → UnitTorus → ℝ)
    (m : ℕ) (A J ε : ℝ) : Prop where
  rate : ∀ j < m, 0 ≤ a j
  double : ∀ j < m, a (j+1) = 2*a j
  base : ∀ j < m, 0 ≤ b j ∧ b (j+1) ≤ b j
  finite : ∀ j < m, ∃ K, ∀ x, ‖F j x‖ ≤ K
  top : ∀ x, U a b F 0 x ≤ A
  price : ∀ j < m, ∀ x, 0 ≤ p j x ∧ p j x ≤ Real.exp J - 1
  change : ∀ j < m, ∀ T ≥ 0, (∀ x, U a b F j x ≤ T) →
    ∀ x, ‖F (j+1) x - F j x‖ ≤ p j x * U a b F j x + ε*T + (b j-b (j+1))

namespace Steps
variable (h : Steps a b F p m A J ε)
include h

open Classical in
def toPath (hd : 0 ≤ d) (hj : 0 ≤ J) (he : 0 ≤ ε)
    (hr : Real.exp (-R) * (Real.exp J - 1) ≤ Real.exp d - 1)
    (hc : ∀ x, ((red m a p d R x).card:ℝ) * J ≤ H) : Path (U a b F) m A d H ε where
  penalty j x := if Active a p d R x j then J else 0
  positive i hi x := by split <;> simp [hj]
  budget x := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact hc x
  top := h.top
  step j h₁ T hT ht x := by
    change envelope (a (j+1)) (b (j+1)) (F (j+1)) x ≤ _
    rw [h.double j h₁]
    apply env_step (p := p j) (h.rate j h₁) (h.base j h₁).1 (h.base j h₁).2
      (h.finite j h₁) he hT (fun y => (h.price j h₁ y).1) _ (h.change j h₁ T hT ht)
    intro y
    have hw := mul_le_of_le_one_left (h.price j h₁ y).1 (window_unit (h.rate j h₁) x y)
    split
    · exact (hw.trans (h.price j h₁ y).2).trans (sub_le_sub_right
        (Real.exp_le_exp.mpr (le_add_of_nonneg_left hd)) _)
    · rename_i hn
      rw [add_zero]
      by_cases hy : a j * dist x y ≤ R
      · exact hw.trans (le_of_not_gt fun hh => hn ⟨y,hy,hh⟩)
      · have hv : window (a j) x y ≤ Real.exp (-R) :=
          Real.exp_le_exp.mpr (by linarith only [hy])
        exact (mul_le_mul hv (h.price j h₁ y).2 (h.price j h₁ y).1 (Real.exp_pos _).le).trans hr

theorem bound (hd : 0 ≤ d) (hj : 0 ≤ J) (he : 0 ≤ ε) (hA : 0 ≤ A)
    (hr : Real.exp (-R) * (Real.exp J - 1) ≤ Real.exp d - 1)
    (hc : ∀ x, ((red m a p d R x).card:ℝ) * J ≤ H)
    (hε : ε*Real.exp H ≤ Real.exp (2*d)-Real.exp d) (x : UnitTorus) :
    U a b F m x ≤ A * Real.exp (2*d*m+H) :=
  (h.toPath hd hj he hr hc).final_bound hd hA hε x

end Steps

end Critical.Shield.Spatial
