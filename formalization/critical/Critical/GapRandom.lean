import Critical.GapEvolution
import Critical.NodeMeasurable

/-!
# A random sequence of physical insertions

At a fixed level the truncated heat operator and the size of the correction are
deterministic. Vectorwise measurability of the mask thus propagates
through the two heat factors. At every level the principal coefficient
is unchanged, and the same pointwise update gives the form identity
used by the spectral gap induction.
-/

noncomputable section
namespace Critical.Screen
open FixedMass PAM4D MeasureTheory Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

def form (A : Hamiltonian) : Form := fun u => (⟪A u,(u:UnitTorusL2)⟫_ℂ).re

variable {Ω : Type*} [MeasurableSpace Ω]

structure Path (A : ℕ → Ω → Hamiltonian) (t : ℕ → ℝ) (last : ℕ) where
  initial : RandomPrincipal (A 0)
  initialReal : ∀ ω u, (⟪A 0 ω u,(u:UnitTorusL2)⟫_ℂ).im = 0
  change : ∀ i, Ω → Change (t (i+1))
  constant : ∀ i < last, ∃ (Φ : UnitTorusOperator) (M : ℝ),
    ∀ ω, (change i ω).Φ = Φ ∧ (change i ω).M = M
  measurable : ∀ i < last, ∀ u, Measurable (fun ω => (change i ω).K u)
  update : ∀ i < last, ∀ ω f, A (i+1) ω f =
    A i ω f + (change i ω).U (f:UnitTorusL2)

namespace Change

theorem measurable_U {t M : ℝ} {Φ : UnitTorusOperator} (b : Ω → Change t)
    (he : ∀ ω, (b ω).Φ = Φ ∧ (b ω).M = M)
    (hm : ∀ u, Measurable (fun ω => (b ω).K u)) (u : UnitTorusL2) :
    Measurable (fun ω => (b ω).U u) := by
  let F : UnitTorusOperator := ((M/t:ℝ):ℂ) • Φ.adjoint
  have hh : (fun ω => (b ω).U u) = (fun ω => F ((b ω).K (Φ u))) := by
    funext ω
    rw [U,correction,(he ω).2,(he ω).1]
    rfl
  rw [hh]
  exact F.continuous.measurable.comp (hm _)

theorem real_U {t : ℝ} (b : Change t) (u : UnitTorusL2) :
    (⟪b.U u,u⟫_ℂ).im = 0 := by
  rw [← inner_conj_symm (b.U u) u,Complex.conj_im,U,b.mask.correction_real,neg_zero]

end Change

namespace Path
variable {A : ℕ → Ω → Hamiltonian} {t : ℕ → ℝ} {last : ℕ} (x : Path A t last)

theorem measurable_U (i : ℕ) (hi : i < last) (u : UnitTorusL2) :
    Measurable (fun ω => (x.change i ω).U u) := by
  obtain ⟨Φ,M,he⟩ := x.constant i hi
  exact Change.measurable_U (x.change i) he (x.measurable i hi) u

private def next (i : ℕ) (hi : i < last) (p : RandomPrincipal (A i)) :
    RandomPrincipal (A (i+1)) where
  c := p.c
  pos := p.pos
  V ω := p.V ω + (x.change i ω).U
  measurable_apply u := by
    letI := separableSpace_unitTorusL2
    exact (p.measurable_apply u).add (x.measurable_U i hi u)
  lowerOrder ω u := by
    rw [x.update i hi,p.lowerOrder,ContinuousLinearMap.add_apply,add_assoc]

/-- Every sample has the same deterministic principal coefficient as at
the initial point. No operator-norm measurability of the masks is used. -/
def random (i : ℕ) (hi : i ≤ last) : RandomPrincipal (A i) := by
  induction i with
  | zero => exact x.initial
  | succ i ih => exact x.next i hi (ih (Nat.le_of_succ_le hi))

theorem random_c (i : ℕ) (hi : i ≤ last) : (x.random i hi).c = x.initial.c := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih (Nat.le_of_succ_le hi)

include x in
theorem real (i : ℕ) (hi : i ≤ last) (ω : Ω) (u : UnitTorusDomain) :
    (⟪A i ω u,(u : UnitTorusL2)⟫_ℂ).im = 0 := by
  induction i with
  | zero => exact x.initialReal ω u
  | succ i ih =>
    rw [x.update i hi,inner_add_left,Complex.add_im,ih (Nat.le_of_succ_le hi),
      Change.real_U,add_zero]

theorem add (i : ℕ) (hi : i < last) (ω : Ω) :
    form (A (i+1) ω) = (x.change i ω).add (form (A i ω)) := by
  funext u
  rw [form,x.update i hi,inner_add_left,Complex.add_re,
    ← inner_conj_symm ((x.change i ω).U u) (u:UnitTorusL2),Complex.conj_re]
  rfl

end Path
end Critical.Screen
