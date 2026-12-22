import PaperAlignment.CommonPhiOperator
import Critical.MeterRecursion

/-! The amplitudes are evaluated at the current anisotropic operator.
This recursion never calls the isotropic CutLayer. -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiStageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {hG : matrixCube G (1/8)} {σ t n : ℝ}

open Screen Method.Vary
open scoped ContinuousMap
local instance commonPhiStageSpace : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
local instance commonPhiStageMeas : MeasurableSpace C(UnitTorus,ℝ) := borel _
local instance commonPhiStageBorel : BorelSpace C(UnitTorus,ℝ) := ⟨rfl⟩

variable {Z : Type} [MeasurableSpace Z] {β τ N : ℝ} {s : Setup β}
  (f : Rule Z) (r : Mesh s N τ) (hG : matrixCube G (1/8)) (hn : 0 < n)

def step (j : ℕ) (u : Sample Z) (z : Z) : Change (r.t (j+1)) where
  σ := r.t (j+1)/n^2
  pos := heatTime (r.pos (j+1)) hn
  Φ := operator hG (r.pos (j+1)) hn
  K := multiplication (f.m j u z)
  mask := multiplication_mask _ (f.range j u z)
  M := s.M
  large := s.amp

def update (j : ℕ) (u : Sample Z) : Sample Z where
  ref := u.ref
  V z := u.V z + (step f r hG hn j u z).U
  meas v := by
    let T := Gauge.insertCLM s.M (r.t (j+1)) (operator hG (r.pos (j+1)) hn)
    have hm : Measurable (fun z => T (f.m j u z) v) :=
      (show Continuous (fun d => T d v) by fun_prop).measurable.comp (f.meas j u)
    exact (u.meas v).add hm
  symm z v w := by
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,inner_add_left,inner_add_right,
      u.symm,Change.U,((step f r hG hn j u z).mask).correction_symmetric]

variable (d : Sample Z)

def stage : ℕ → Sample Z
  | 0 => d
  | j+1 => update f r hG hn j (stage j)

theorem principal (j : ℕ) : (stage f r hG hn d j).ref = d.ref := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

def change (z : Z) (j : ℕ) := step f r hG hn j (stage f r hG hn d j) z

theorem full_apply (z : Z) (j : ℕ) (u : UnitTorusDomain) :
    (stage f r hG hn d (j+1)).A z u =
      (stage f r hG hn d j).A z u + (change f r hG hn d z j).U (u:UnitTorusL2) := by
  rw [Sample.apply, Sample.apply]
  exact (add_assoc _ _ _).symm

theorem full_form (z : Z) (j : ℕ) :
    form ((stage f r hG hn d (j+1)).A z) =
      (change f r hG hn d z j).add (form ((stage f r hG hn d j).A z)) := by
  funext u
  rw [form,full_apply,inner_add_left,Complex.add_re,
    ← inner_conj_symm ((change f r hG hn d z j).U u) (u:UnitTorusL2),Complex.conj_re]
  rfl

theorem correction_bound (z : Z) (j : ℕ) :
    ‖(change f r hG hn d z j).U‖ ≤ s.M/r.t (j+1) := by
  let c := change f r hG hn d z j
  refine (c.mask.correction_norm s.M (r.t (j+1)) c.Φ).trans ?_
  have h := div_nonneg s.nonneg (r.pos (j+1)).le
  rw [abs_of_nonneg h]
  have hc : ‖c.Φ‖ ≤ 1 := contract hG (r.pos (j+1)) hn
  exact mul_le_of_le_one_right h (pow_le_one₀ (norm_nonneg _) hc)

#print axioms full_form
#print axioms correction_bound
end Critical.Shield.Prescribed.Phi
