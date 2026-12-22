import Critical.ContactQuarterForms
import Critical.JointOffSnapshots

/-! The screened snapshot immediately after a decision uses exactly
the tape that drove the decision. There is no need for a future level. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance pairPostTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200

open Readout Modes Seed Method
attribute [local instance] Critical.fourier_separable

variable {β N τ n w δ : ℝ} {s : Setup β}
  (i : Cutoff) (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (hn : 0 < n) (j : ℕ)

theorem post_snapshots {G : KineticMatrix} (hG : matrixCube G (1/8))
    (fit : Fits s N n m.width.B) (good : s.Good N n)
    (hp : Seed.Principal (matrixKinetic G hG))
    (hc : ∀ u, τ*‖(base i B c (matrixKinetic G hG) j).V u‖ ≤ 1/8)
    (hj : j < r.k) (hw : 0 < w) (hu : w^2 = r.t (j+1)) :
    ∃ p : Tape j → Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) (10*s.δ),
      (∀ u, (p u).U = (m.startAt i r B c (matrixKinetic G hG)
        (matrixHeat G hG) hn j (j+1)).V u) ∧
      (∀ u, ‖(p u).U‖ ≤ s.potential/τ) ∧
      (∀ u, Decay.Prepared (p u).U w heatCost) := by
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  let b := base i B c d j
  let f := (m.replay r a j n).flow r hn b
  let y := m.startAt i r B c d a hn j (j+1)
  let h (u : Tape j) := f.run b u hp (hc u) good (m.replay_geometry i r B c d hn j hG fit rfl u)
  have he (u : Tape j) : y.A u = d.D + (y.V u).toLinearMap.comp UnitTorusDomain.subtype := by
    rw [Sample.A,show y.ref = d from m.base_ref i r B c d a hn j (j+1)]
  have hs (u : Tape j) :
      Nonempty (Stage a (d.D + (y.V u).toLinearMap.comp UnitTorusDomain.subtype) (w^2)
        (10*s.δ)) := by
    rw [← he u]
    have ht : (h u).t (j+1) = r.t (j+1) := f.time b _
    apply stage y u (sq_pos_of_pos hw) (mul_pos (by norm_num) s.pos)
    exact (h u).evolution.at_radius hj (ht.le.trans hu.ge)
      (by rw [ht]; exact hu.le.trans (le_mul_of_one_le_left (r.pos _).le (by linarith only [s.pos])))
  refine ⟨fun u => ⟨y.V u,y.symm u,Classical.choice (hs u)⟩,fun _ => rfl,
    fun u => amplitude (h u) (j+1) hj,?_⟩
  intro u ψ k H hk
  exact tape_cost_closed i m r B c d a hn j fit good (j+1) hj hw hu.ge u H hk

end Critical.Shield.Alarm
