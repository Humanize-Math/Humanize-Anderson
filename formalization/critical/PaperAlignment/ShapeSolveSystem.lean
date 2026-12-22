import PaperAlignment.ShapeSolveEntry

/-! The inhomogeneous shape response and the twelve homogeneous end conditions. -/
noncomputable section
namespace Critical.Tangent.Match.ShapeSolve
open Filter Set Topology
set_option maxHeartbeats 850000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {r : Readings E} {N W R a b M : ℝ} {H : E} {p : Budget}

/-- Insert the shape component into the kinetic coordinates before evaluation. -/
def translate (H : E) : Velocity E →ₗ[ℝ] Velocity E where
  toFun x := (x.1,x.2.1,x.2.2.1,x.1 • H + x.2.2.2)
  map_add' x y := by simp [add_smul,add_add_add_comm]
  map_smul' k x := by simp [smul_add,mul_smul]

def translated (r : Readings E) (H : E) : Readings E where
  m i := (r.m i).comp (translate H)
  b i := (r.b i).comp (translate H)
  z i := (r.z i).comp (translate H)
  D i x := r.D i (translate H x)
  U i x := r.U i (translate H x)
  F i x := r.F i (translate H x)

def test (p : Budget) (a b : ℝ) (H : E) :=
  (translate H).comp (trial a b p.g)

theorem test_coordinates (p : Budget) (a b : ℝ) (H : E) (x : Data E) :
    test p a b H (1,x) = (1,a+x.1,b+p.g*x.2.1,H+x.2.2) := by
  simp [test,translate,trial]

/-- Initial scalar bounds and the six one-block estimates are imposed on the
physical rows before solving the terminal system. -/
structure Compression (r : Readings E) (p : Budget) (M a b : ℝ) (H : E) : Prop where
  positive : 0 ≤ M
  partials : Partials (r.m 0) (r.b 0) p.C p.g p.ε
  point : ∀ x, r.D 0 (test p a b H x) ≤ p.C * Readings.size M x
  mean : ∀ x, let v := test p a b H x
    ‖r.z 0 v - x.2.2.2‖ + r.F 0 v ≤
      p.A*p.g*(|x.1| * M) + p.ε*expense x.2.1 x.2.2.1 ‖x.2.2.2‖
  cubic : ∀ x, r.U 0 (test p a b H x) ≤ p.A*p.g^3 * Readings.size M x
  bounds : ∀ v, ∀ i ≤ p.J, 0 ≤ r.D i v ∧ 0 ≤ r.U i v ∧ 0 ≤ r.F i v
  steps : ∀ x, let v := test p a b H x
    ∀ i < p.J, r.Step p v (p.W i*(Readings.size M x + peak p (r.series v))) i

namespace Compression
variable (h : Compression r p M a b H)
include h

theorem initial : (translated r H).Initial p M a b := by
  refine ⟨h.positive,?_,h.point,h.mean,h.cubic⟩
  have he (x : Data E) : translate H (0,x) = (0,x) := by simp [translate]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [translated,LinearMap.comp_apply,he] using h.partials.scalar
  · simpa only [translated,LinearMap.comp_apply,he] using h.partials.noise
  · intro U
    simpa only [translated,LinearMap.comp_apply,he] using h.partials.matrix U
  · simpa only [translated,LinearMap.comp_apply,he] using h.partials.massVar
  · simpa only [translated,LinearMap.comp_apply,he] using h.partials.noiseVar
  intro U
  simpa only [translated,LinearMap.comp_apply,he] using h.partials.matrixVar U

theorem iteration : (translated r H).Iteration p M a b := by
  refine ⟨fun v => h.bounds (translate H v),?_⟩
  intro x v i hi
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.steps x i hi
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

omit h in
def system (h : Compression r p M a b H) (hm : r.m 0 (1,a,b,H) = 0)
    (hv : r.b 0 (1,a,b,H) = 0) : MatrixTrial E p M :=
  Readings.shoot h.iteration h.initial
    (by simpa [translated,translate] using hm) (by simpa [translated,translate] using hv)

theorem solve [FiniteDimensional ℝ E] (hm : r.m 0 (1,a,b,H) = 0)
    (hv : r.b 0 (1,a,b,H) = 0) :
    ∃! x : Data E, r.matrix p.J (test p a b H (1,x)) = 0 :=
  (h.system hm hv).solve 1

theorem chain (hm : r.m 0 (1,a,b,H) = 0) (hv : r.b 0 (1,a,b,H) = 0) (x : Data E) :
    Blocks p (r.series (test p a b H (1,x))) M x.1 x.2.1 ‖x.2.2‖ := by
  have he := (h.system hm hv).chain 1 x
  rw [abs_one,one_mul] at he
  exact he

end Compression
end Critical.Tangent.Match.ShapeSolve
