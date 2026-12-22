import Critical.OriginColumns
import Critical.TangentFourthProjection

noncomputable section
namespace Critical.TwoLoop.Return.Difference.Fourth
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovFourthGaugeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
variable {ε τ C D A B T R : ℝ} {F G : I → ℂ} {Q : KineticMatrix}

open TwoLoop.Physical (bowl bowl_even bowl_zero)
open Tangent.Match (project)
variable {f g : I → ℝ} {a b k : I}

def remainder (f : I → ℝ) (k : I) := f k - f 0 - bowl (Tangent.Match.tensor (project f)) k

def size (f : I → ℝ) := ⨆ k : I, |remainder f k| / (1 + frequency k)^2

def limit (τ : ℝ) (f : I → ℝ) := size f / τ

structure Estimate (f : I → ℝ) (T : ℝ) : Prop where
  pos : 0 ≤ T
  test : ∀ k : I, |remainder f k| ≤ T*(1+frequency k)^2

theorem Control.estimate (h : Control f T) (he : ∀ k, f (-k) = f k) :
    Estimate f (20480*T) := by
  have ht := h.nonneg
  refine ⟨by positivity,fun k => (h.recover he k).trans ?_⟩
  have hn : 0 ≤ frequency k := squareSum_nonneg _
  gcongr
  linarith

theorem remainder_add (f g : I → ℝ) (k : I) :
    remainder (f+g) k = remainder f k + remainder g k := by
  simp only [remainder,map_add,Pi.add_apply,bowl,Tangent.Match.tensor,
    matrixForm,Matrix.of_apply,add_mul,Finset.sum_add_distrib]
  ring

theorem remainder_smul (c : ℝ) (f : I → ℝ) (k : I) :
    remainder (c • f) k = c * remainder f k := by
  simp only [remainder,map_smul,Pi.smul_apply,smul_eq_mul,bowl,Tangent.Match.tensor,
    matrixForm,Matrix.of_apply,mul_assoc,← Finset.mul_sum]
  ring

namespace Estimate

theorem add (h : Estimate f A) (v : Estimate g B) : Estimate (f+g) (A+B) := by
  refine ⟨add_nonneg h.pos v.pos,fun k => ?_⟩
  rw [remainder_add,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h.test k) (v.test k))

theorem scale (h : Estimate f A) (c : ℝ) : Estimate (c • f) (|c| * A) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.pos,fun k => ?_⟩
  rw [remainder_smul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.test k) (abs_nonneg _)

theorem scalar (h : Estimate f T) (k : I) :
    |remainder f k| / (1+frequency k)^2 ≤ T := by
  have hn : 0 ≤ frequency k := squareSum_nonneg _
  exact (div_le_iff₀ (by positivity)).mpr (h.test k)

theorem upper (h : Estimate f T) : size f ≤ T := by
  exact ciSup_le h.scalar

theorem sharp (h : Estimate f T) : Estimate f (size f) := by
  have hh (k : I) : |remainder f k| / (1+frequency k)^2 ≤ size f :=
    le_ciSup (f := fun k : I => |remainder f k|/(1+frequency k)^2)
      (show BddAbove _ from ⟨T,by rintro _ ⟨l,rfl⟩;exact h.scalar l⟩) k
  refine ⟨(div_nonneg (abs_nonneg _) (sq_nonneg _)).trans (hh 0),fun k => ?_⟩
  have hn : 0 ≤ frequency k := squareSum_nonneg _
  exact (div_le_iff₀ (by positivity)).mp (hh k)

theorem read (h : Estimate f T) (ht : 0 < τ) (k : I) :
    |f k - f 0 - bowl (Tangent.Match.tensor (project f)) k| ≤
      τ*limit τ f*(1+frequency k)^2 := by
  rw [limit,mul_div_cancel₀ _ ht.ne']
  exact h.sharp.test k

end Estimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
open Tangent Tangent.Origin Tangent.Match

theorem initial_cost {p : Velocity E →ₗ[ℝ] (I → ℝ)}
    (h : ∀ x, ∃ T, Estimate (p x) T) (ht : 0 < τ) : InitialCost (fun x => limit τ (p x)) := by
  constructor
  · intro x y
    obtain ⟨A,hA⟩ := h x
    obtain ⟨B,hB⟩ := h y
    simp only [map_add,limit,← add_div]
    exact div_le_div_of_nonneg_right (hA.sharp.add hB.sharp).upper ht.le
  · intro c x
    obtain ⟨A,hA⟩ := h x
    simp only [map_smul,limit,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hA.sharp.scale c).upper ht.le

end Critical.TwoLoop.Return.Difference.Fourth

