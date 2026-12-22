import PaperAlignment.KineticMovingPair
import Critical.AlarmRepairLimit

/-! A physical weak equation at one input suffices for the exclusion argument. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance expansionPhysicalBaseUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100



variable {F : KineticMatrix} (h : F.det ≠ 0) {s : ℝ} {hs : 0 < s}
  {v u f : H}

structure PhysicalSolution (v u f : H) {s : ℝ} (hs : 0 < s) where
  D : X → ℝ
  a : ℝ
  positive : 0 < a
  nonnegative : ∀ᵐ x ∂(volume : Measure X), 0 ≤ D x
  four : MemLp (⇑u) 4 volume
  added : Integrable (fun x => D x * u x)
  equation : WeakElliptic (Fᵀ*F) u (fun x =>
    (f - correction h hs u : H) x + rareFormFirstSource v D a u x)

def PhysicalSolution.pull (hr : PhysicalSolution h v u f hs) :
    Solution (potential h v) (unitary h u) (unitary h f) hs where
  B := hr.D ∘ change h
  μ := hr.a
  pos := hr.positive
  nonnegative := (quasi h).ae hr.nonnegative
  four := pull_four h hr.four
  cost := pull_added h hr.added
  weak := weak_pull h (unitary_coe h u) (pull_source h hs f u v hr.a hr.D) hr.equation

def Screen.forcing {a : ℝ} {D : X → ℝ} {R : Form.Op}
    (hr : Screen h hs v a D R) (f : H) : PhysicalSolution h v (R f) f hs :=
  ⟨D,a,hr.positive,hr.nonnegative,hr.four f,hr.added f,hr.equation f⟩

theorem unit_correction (hs : 0 < s) (f : H) :
    unitary h (correction h hs f) = rareEuclideanCorrection hs (unitary h f) := by
  rw [correction,revert_apply,LinearIsometryEquiv.apply_symm_apply]

theorem unit_budget (hv : ‖v‖ ≤ (99/100)*sharpConstant (Fᵀ*F)) :
    ‖potential h v‖ ≤ (99/100)*Real.sqrt sobolevSq := by
  rw [show (99:ℝ)/100 = 1 - 1/100 by norm_num] at hv ⊢
  exact potential_small h hv

end Critical.Modes.Anisotropic
