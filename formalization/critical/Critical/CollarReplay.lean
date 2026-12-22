import Critical.CollarPhysical
import Critical.LocalUpperPhysical
import Critical.LocalRefreshSample

/-! Replaying a finite tape needs no probabilistic gap assumption.
Both the reference tape and the replenished tape are arbitrary here. -/
noncomputable section
namespace Critical.Shield.Method
open Seed Collar PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped ContinuousMap FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000

variable {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (i : Cutoff) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

def initial (ω : Tape j) :=
  clampedPotential B i.strength i.ε (ω 0) - ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ)

theorem base_mul (ω : Tape j) :
    (base i B c d j).V ω = -torusMultiplication (initial i B c j ω) := rfl

variable {G : KineticMatrix} (hG : matrixCube G (1/8))

theorem replay_ready (fit : Fits s N n m.width.B)
    (hg : s.Good N n) (hn' : 2 ≤ n) (hp : Principal (matrixKinetic G hG))
    (hB : 0 < B) (hτ : τ*(|c-1| + B/i.ε^2) ≤ 1/8)
    (hj : j < r.k) (x : Cells.Mask (r.tiles j).n) (ω : Tape j) :
    let l := m.staged i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j j
    let w := Real.sqrt (r.t (j+1)/2)
    Ready hG (l.sample x) ω w uniformCost s.δ ∧ speed w ((l.sample x).A ω) := by
  let b := base i B c (matrixKinetic G hG) j
  let f := m.replay r (matrixHeat G hG) j n
  have hc : ‖b.V ω‖ ≤ |c-1| + B/i.ε^2 := by
    rw [base_mul,norm_neg,add_comm]
    exact initialEffectivePotential_norm_le hB.le _ _ _
  have ht := (r.pos 0).trans_eq r.start
  have hy : τ*‖b.V ω‖ ≤ 1/8 := (mul_le_mul_of_nonneg_left hc ht.le).trans hτ
  exact physical (f.paint r hn b) r hn b fit hn' j hj x ω hG rfl
    (f.principal r hn b j) (initial i B c j ω) rfl
    ((f.flow r hn b).run b ω hp hy hg (m.replay_geometry i r B c _ hn j hG fit rfl ω))

end Critical.Shield.Method
