import Critical.TangentThirdRouting


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextLinearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
variable {s t C M r : ℝ}

variable {μ} {X Y Z : Random Ω}

structure FiniteSlot (μ : Measure Ω) (X : Random Ω) : Prop where
  meas : AEStronglyMeasurable X μ
  bound : ∃ K : ℝ, ∀ z, ‖X z‖ ≤ K

theorem FiniteSlot.mul (h : FiniteSlot μ X) (k : FiniteSlot μ Y) :
    FiniteSlot μ (X*Y) := by
  obtain ⟨A,hA⟩ := h.bound
  obtain ⟨B,hB⟩ := k.bound
  refine ⟨h.meas.mul k.meas,A*B,fun z => ?_⟩
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul (hA z) (hB z) (norm_nonneg _) ((norm_nonneg _).trans (hA z))

theorem FiniteSlot.right (h : FiniteSlot μ Y) (hx : Integrable X μ) :
    Integrable (X*Y) μ := by
  rw [mul_comm]
  exact hx.bdd_mul h.meas h.bound

variable {V : Type} [AddCommGroup V] [Module ℝ V]

def nextLin (T : V →ₗ[ℝ] Random Ω) (Y : Random Ω) : V →ₗ[ℝ] Random Ω where
  toFun x := T x * Y
  map_add' x y := by rw [map_add,add_mul]
  map_smul' c x := by rw [map_smul,RingHom.id_apply,smul_mul_assoc]

def meanLin (T : V →ₗ[ℝ] Random Ω) (hT : ∀ x, Integrable (T x) μ) :
    V →ₗ[ℝ] ℂ where
  toFun x := avg μ (T x)
  map_add' x y := by simp only [map_add,avg,Pi.add_apply,integral_add (hT x) (hT y)]
  map_smul' c x := by simp only [map_smul,RingHom.id_apply,avg,Pi.smul_apply,integral_smul]

theorem linear_triple {T : V →ₗ[ℝ] Random Ω} (hT : ∀ x, Integrable (T x) μ)
    (hy : FiniteSlot μ Y) (hz : FiniteSlot μ Z) :
    ∃ L : V →ₗ[ℝ] ℂ, ∀ x, L x = triple μ (T x) Y Z := by
  let L₀ := meanLin T hT
  let L₁ := meanLin (nextLin T Y) (fun x => hy.right (hT x))
  let L₂ := meanLin (nextLin T Z) (fun x => hz.right (hT x))
  let L₃ := meanLin (nextLin (nextLin T Y) Z) (fun x => hz.right (hy.right (hT x)))
  refine ⟨L₃ - avg μ Z • L₁ - avg μ Y • L₂ - avg μ (Y*Z) • L₀ +
      (2*avg μ Y*avg μ Z) • L₀,fun x => ?_⟩
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    L₃,L₂,L₁,L₀,meanLin,nextLin,LinearMap.coe_mk,AddHom.coe_mk,triple]
  ring

structure System (Ω V : Type) [AddCommGroup V] [Module ℝ V] where
  sample : I → I → Random Ω
  change : I → I → V →ₗ[ℝ] Random Ω

namespace System

variable (b : System Ω V)

def channels (x : V) : Channels Ω :=
  fun i j => ⟨b.sample i j,b.change i j x⟩

structure Good (μ : Measure Ω) : Prop where
  values : ∀ i j, FiniteSlot μ (b.sample i j)
  responses : ∀ i j x, Integrable (b.change i j x) μ

def readings (μ : Measure Ω) (x : V) (k : I) := third μ (b.channels x) k

variable {b}

theorem Good.linear (h : b.Good μ) :
    ∃ L : V →ₗ[ℝ] (I → ℂ), ∀ x, L x = b.readings μ x := by
  have he (k : I) : ∃ l : V →ₗ[ℝ] ℂ, ∀ x, l x = b.readings μ x k := by
    obtain ⟨f,hf⟩ := linear_triple (h.responses 0 0) (h.values 0 k) (h.values k 0)
    obtain ⟨g,hg⟩ := linear_triple (h.responses 0 k) (h.values 0 0) (h.values k 0)
    obtain ⟨u,hu⟩ := linear_triple (h.responses k 0) (h.values 0 0) (h.values 0 k)
    refine ⟨f+g+u,fun x => ?_⟩
    simp only [LinearMap.add_apply,hf,hg,hu,readings,third,d3,channels]
    rw [triple_swap μ (b.change 0 k x),triple_swap μ (b.change k 0 x),
      triple_tail μ _ (b.change k 0 x)]
  choose l hl using he
  exact ⟨LinearMap.pi l,fun x => funext (fun k => hl k x)⟩

end System

end Critical.Tangent.Cubic
