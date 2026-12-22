import PaperAlignment.ShapeQuartic
import PaperAlignment.ShapeFamily

/-! Piecewise shape comparison at a common cutoff. Bare masses are free
at all interior mesh points. All inequalities below are local in the
mesh index. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

open TwoLoop.Return.FinitePart VaryEndpoint

def mix (φ ψ : UnitTorusMollifier) (h : ℝ) :=
  if h₀ : h ≤ 0 then φ else if h₁ : 1 ≤ h then ψ else
    segment φ ψ h ⟨le_of_not_ge (by assumption),le_of_not_ge (by assumption)⟩

structure Mesh where
  steps : ℕ
  pos : 0 < steps
  p : ℕ → Frame
  c : ℕ → ℝ
  start : (p 0).G = 1
  same : ∀ l, (p l).i.ε = (p 0).i.ε

namespace Mesh

variable (a : Mesh)

def shape (φ ψ : UnitTorusMollifier) (l : ℕ) := mix φ ψ (l / (a.steps:ℝ))
def state (φ ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (l : ℕ) :=
  (a.p l).law (a.shape φ ψ l) W (a.c l)

def total (φ ψ : UnitTorusMollifier) (l : ℕ) :=
  clock (a.p l).i (a.p l).G + correction (a.shape φ ψ l)

theorem first : a.shape φ ψ 0 = φ := by simp [shape,mix]
theorem last : a.shape φ ψ a.steps = ψ := by
  have hp : (a.steps:ℝ) ≠ 0 := by exact_mod_cast a.pos.ne'
  simp [shape,div_self hp,mix]

theorem telescope {X : Type*} [PseudoMetricSpace X] (g : ℕ → X) (r : ℝ)
    (h : ∀ l < a.steps, dist (g l) (g (l+1)) ≤ r) :
    dist (g 0) (g a.steps) ≤ a.steps * r := by
  suffices hh : ∀ n ≤ a.steps, dist (g 0) (g n) ≤ n * r from hh _ le_rfl
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    refine (dist_triangle _ (g n) _).trans ((add_le_add (ih (by omega))
      (h n hn)).trans_eq ?_)
    push_cast
    ring

structure Pieces (φ ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (v e d : ℝ) : Prop where
  laws : ∀ l < a.steps, Paper.BL.ld (a.state φ ψ W l) (a.state φ ψ W (l+1)) ≤ v
  times : ∀ l < a.steps, |a.total φ ψ (l+1)-a.total φ ψ l| ≤ e
  matrix : ∀ l < a.steps, ∀ i j, |(a.p (l+1)).G i j - (a.p l).G i j| ≤ d

variable {a} {v e d : ℝ} (h : a.Pieces φ ψ W v e d)
include h

theorem Pieces.law_bound :
    Paper.BL.ld (physicalLaw φ W (a.p 0).i (a.c 0))
      ((a.p a.steps).law ψ W (a.c a.steps)) ≤ a.steps*v := by
  have ht := a.telescope ((Paper.BL.homeo (Z := Fourier)).symm ∘ a.state φ ψ W)
    v h.laws
  change Paper.BL.ld (a.state φ ψ W 0) (a.state φ ψ W a.steps) ≤ _ at ht
  rwa [state,state,a.first,a.last,Frame.at_one _ φ W a.start] at ht

theorem Pieces.shift (u : ℝ) :
    |error (u+correction φ-correction ψ) (a.p a.steps).i (a.p a.steps).G -
      Cutoff.error u (a.p 0).i| ≤ a.steps*e := by
  have ht := a.telescope (a.total φ ψ) e fun l hl => by
    rw [dist_comm,Real.dist_eq]
    exact h.times l hl
  have he : (a.p a.steps).i.length = (a.p 0).i.length := by
    rw [Cutoff.length,Cutoff.length,a.same a.steps]
  rw [dist_comm,Real.dist_eq,total,total,a.first,a.last,a.start,show clock (a.p 0).i 1 =
      (a.p 0).i.y * Real.sqrt (1:Modes.KineticMatrix).det from rfl,
    Matrix.det_one,Real.sqrt_one,mul_one] at ht
  unfold error Cutoff.error
  rw [he]
  convert ht using 2
  ring

theorem Pieces.kinetic : Modes.matrixCube (a.p a.steps).G (a.steps*d) := by
  intro i j
  have ht := a.telescope (fun l => (a.p l).G i j) d fun l hl => by
    rw [dist_comm,Real.dist_eq]
    exact h.matrix l hl i j
  dsimp only at ht
  rw [dist_comm, Real.dist_eq, a.start] at ht
  exact ht

end Mesh
end Critical.Shape
