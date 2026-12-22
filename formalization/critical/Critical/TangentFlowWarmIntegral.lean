import Critical.TangentFlowGuardSlot


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmIntegralFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Representation by a single averaged kernel allows any bounded linear
observable on that kernel to be moved through the expectation. -/
def Represent (f : (E →L[ℂ] ℂ) → ℂ) : Prop := ∃ x : E, ∀ L, f L = L x

variable {f g : (E →L[ℂ] ℂ) → ℂ}

omit [CompleteSpace E] in
theorem Represent.add (h : Represent (E:=E) f) (k : Represent (E:=E) g) :
    Represent (E:=E) (fun L : (E →L[ℂ] ℂ) => f L + g L) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  exact ⟨x+y,fun L : (E →L[ℂ] ℂ) => by dsimp only; rw [hx,hy,map_add]⟩

omit [CompleteSpace E] in
theorem Represent.sub (h : Represent (E:=E) f) (k : Represent (E:=E) g) :
    Represent (E:=E) (fun L : (E →L[ℂ] ℂ) => f L - g L) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  exact ⟨x-y,fun L : (E →L[ℂ] ℂ) => by dsimp only; rw [hx,hy,map_sub]⟩

omit [CompleteSpace E] in
theorem Represent.left (h : Represent (E:=E) f) (a : ℂ) : Represent (E:=E) (fun L : (E →L[ℂ] ℂ) => a*f L) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨a • x,fun L : (E →L[ℂ] ℂ) => by dsimp only; rw [hx,map_smul,smul_eq_mul]⟩

omit [CompleteSpace E] in
theorem Represent.right (h : Represent (E:=E) f) (a : ℂ) : Represent (E:=E) (fun L : (E →L[ℂ] ℂ) => f L*a) := by
  simpa only [mul_comm] using h.left a

def KernelRow (μ : Measure Ω) (p : ℝ≥0∞) (X : (E →L[ℂ] ℂ) → Random Ω) : Prop :=
  ∃ x : Ω → E, MemLp x p μ ∧ ∀ L z, X L z = L (x z)

namespace KernelRow
variable {X : (E →L[ℂ] ℂ) → Random Ω} {Y : Random Ω} {p q : ℝ≥0∞}

omit [CompleteSpace E] in
theorem times (h : KernelRow (E:=E) μ p X) (hy : MemLp Y ∞ μ) :
    KernelRow (E:=E) μ p (fun L : (E →L[ℂ] ℂ) => X L * Y) := by
  obtain ⟨x,hx,he⟩ := h
  refine ⟨Y • x,hx.smul hy,fun L z => ?_⟩
  dsimp only
  rw [Pi.mul_apply,he]
  change L (x z) * Y z = L (Y z • x z)
  rw [map_smul,smul_eq_mul,mul_comm]

omit [CompleteSpace E] in
theorem combined (h : KernelRow (E:=E) μ p X) (hy : MemLp Y q μ)
    [ENNReal.HolderTriple q p 1] : KernelRow (E:=E) μ 1 (fun L : (E →L[ℂ] ℂ) => X L * Y) := by
  obtain ⟨x,hx,he⟩ := h
  refine ⟨Y • x,hx.smul hy,fun L z => ?_⟩
  dsimp only
  rw [Pi.mul_apply,he]
  change L (x z) * Y z = L (Y z • x z)
  rw [map_smul,smul_eq_mul,mul_comm]

theorem represent [IsFiniteMeasure μ] (h : KernelRow (E:=E) μ p X) (hp : 1 ≤ p) :
    Represent (E:=E) (fun L : (E →L[ℂ] ℂ) => avg μ (X L)) := by
  obtain ⟨x,hx,he⟩ := h
  exact ⟨∫ z, x z ∂μ,fun L : (E →L[ℂ] ℂ) => by
    simp only [avg,he]
    exact (L.integral_comp_comm (hx.integrable hp))⟩

end KernelRow

end Warm

end Critical.Tangent.Cubic
