import PaperAlignment.ExpandingTorus
import PaperAlignment.ShortComplete

/-! The actual expanding torus, with no restriction on the support of the test. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory ShortTest
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {c B L : ℝ} (d : LocalPlan c) (q : Plan d.s.β) (m : Method q.setup)

open Alarm Spatial
variable [StandardBorelSpace Ω] [Nonempty Ω]

open Expansion

def ExpandedStatement {N D ξ α : ℝ} (e : Record.Band φ (Seed.copy W 0) N D ξ α)
    (b T C γ : ℝ) : Prop :=
  let w := Real.exp (-b*N)
  letI : Fact (0 < w⁻¹) := ⟨inv_pos.mpr (Real.exp_pos _)⟩
  ∀ f : PhysicalTorusL2 w⁻¹,
    (∫ y, ‖f y‖) + ‖f‖ ≤ T →
    (∀ᵐ x ∂(volume : Measure UnitTorus),
      U w⁻¹ f x = ((w⁻¹ ^ 2 : ℝ) : ℂ) * f (expand w⁻¹ x)) ∧
    ∀ F : ℝ → ℝ, (∀ x, |F x| ≤ 1) → (∀ x y, |F x-F y| ≤ |x-y|) →
      EntryError (law P) w (U w⁻¹ f) e.R (PositiveEnd.inverse e) F ≤ C*Real.exp (-γ*N)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem expand_tests {N D ξ α b T C γ : ℝ} {e : Record.Band φ (Seed.copy W 0) N D ξ α}
    (h : ShortStatement W φ e b T C γ) : ExpandedStatement W φ e b T C γ := by
  let w := Real.exp (-b*N)
  letI : Fact (0 < w⁻¹) := ⟨inv_pos.mpr (Real.exp_pos _)⟩
  intro f hf
  have ha : 0 ≤ ∫ y, ‖f y‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hc : (∫ y, ‖f y‖) ≤ T := (le_add_of_nonneg_right (norm_nonneg _)).trans hf
  refine ⟨U_formula w⁻¹ f,h (U w⁻¹ f) ?_ ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact (le_add_of_nonneg_left ha).trans hf
  · rw [U_L1,inv_inv,mul_comm (w^2)]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

def ExpandedAtPoint {j : ℕ} (p : Record.Point (scale j) L) (B b T C γ : ℝ) : Prop :=
  ∃ (h : Available W φ d q m p B) (hv : RecordValid d q p)
    (ha : RecordBound W φ d q m p B) (hp : Record.Parameters φ (Seed.copy W 0) p d.s.β d.s.β),
    Nonempty (Mesh q.setup (scale j) (micro (L+1) B p.i)) ∧
    ∀ r : Mesh q.setup (scale j) (micro (L+1) B p.i),
      ExpandedStatement W φ (experiment W φ d q m p h hv ha r hp) b T C γ


theorem expanding_shorttest (hl : 0 ≤ L) (hd₀ : 63 ≤ d.power)
    (hu : d.s.β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∃ (q : Plan d.s.β) (m : Method q.setup),
      d.s.β ≤ 10*q.δ ∧ q.δ ≤ d.s.β ∧ m.ReadyBasis φ (L+1) B ∧
      ∀ A J T : ℝ, ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ j in atTop,
      ∀ p : Record.Point (scale j) L, PointBounds p d.s.β J → RecordedStrip W φ d q m p B A →
      ExpandedAtPoint W φ d q m p B d.s.b T C γ := by

  filter_upwards [constructed_shorttest W φ d hl hd₀ hu] with B ⟨q,m,hd,hδ,hb,hs⟩
  refine ⟨q,m,hd,hδ,hb,?_⟩
  intro A J T
  obtain ⟨C,γ,hc,hγ,he⟩ := hs A J T
  refine ⟨C,γ,hc,hγ,?_⟩
  filter_upwards [he] with j hj
  intro p hp hcap
  obtain ⟨h,hv,ha,hr,hn,h₀⟩ := hj p hp hcap
  exact ⟨h,hv,ha,hr,hn,fun r => expand_tests W φ (h₀ r)⟩

#print axioms expanding_shorttest
end Critical.Shield.Method
