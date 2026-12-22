import Critical.AlarmMassImpact
import Critical.AlarmMassSupport
import Critical.AlarmMassBase

/-! The two screened media on a common completed tape, just before
and just after a genuine insertion. The jump and its norm are derived
from the actual dose in the replayed evolution. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β N τ n κ : ℝ} {s : Setup β}
    (i : Cutoff) (m : Method s) (r : Mesh s N τ)
    (B c : ℝ) (hn : 0 < n) (j : ℕ)
    {G : KineticMatrix} (hG : matrixCube G (1/8))

abbrev crossRadius {β N τ : ℝ} {s : Setup β} (r : Mesh s N τ) (j : ℕ) :=
  Real.sqrt (r.t (j+1))

abbrev CrossMedium (s : Setup β) (hG : matrixCube G (1/8)) (w : ℝ) :=
  Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) (10*s.δ)

structure Crossing (κ : ℝ) where
  valid : j+1 < r.k
  gap : 0 < κ
  pre : Tape j → CrossMedium s hG (crossRadius r j)
  post : Tape j → CrossMedium s hG (crossRadius r j)
  before : ∀ u, (pre u).U =
    (m.startAt i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j j).V u
  after : ∀ u, (post u).U =
    (m.startAt i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j (j+1)).V u
  first : ∀ u, (pre u).Transfer (crossRadius r j) κ
  last : ∀ u, (post u).Transfer (crossRadius r j) κ
  first_bound : ∀ u, ‖(pre u).U‖ ≤ s.potential/τ
  last_bound : ∀ u, ‖(post u).U‖ ≤ s.potential/τ
  increment : ∀ u, ‖(post u).U-(pre u).U‖ ≤ 4*s.M/(crossRadius r j)^2

theorem crossing (fit : Fits s N n m.width.B) (good : s.Good N n)
    (hp : Seed.Principal (matrixKinetic G hG))
    (hc : ∀ u, τ*‖(base i B c (matrixKinetic G hG) j).V u‖ ≤ 1/8)
    (hj : j+1 < r.k) (hs : Slope (10*s.δ) κ)
    (hπ : 2*Real.pi*crossRadius r j ≤ 1) :
    Nonempty (Crossing i m r B c hn j hG κ) := by
  let w := crossRadius r j
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  let b := base i B c d j
  let f := (m.replay r a j n).flow r hn b
  let y := m.startAt i r B c d a hn j (j+1)
  let h (u : Tape j) := f.run b u hp (hc u) good (m.replay_geometry i r B c d hn j hG fit rfl u)
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have hw' : w^2 = r.t (j+1) := Real.sq_sqrt (r.pos _).le
  have hu : w ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by rw [one_pow]; exact r.unit _ hj.le⟩
  have hj' : j < r.k := (Nat.lt_succ_self _).trans hj
  obtain ⟨q,hq,hq',hq''⟩ := snapshots i m r B c hn j hG fit good hp hc hj' hw
    ((r.step j hj').1.trans hw'.ge) hw'.le
  have he (u) : y.A u = d.D + (y.V u).toLinearMap.comp UnitTorusDomain.subtype := by
    rw [Sample.A,show y.ref = d from m.base_ref i r B c d a hn j (j+1)]
  have he' (u : Tape j) :
      Nonempty (Stage a (d.D + (y.V u).toLinearMap.comp UnitTorusDomain.subtype)
        (w^2) (10*s.δ)) := by
    rw [← he u]
    have ht : (h u).t (j+1) = r.t (j+1) := f.time b _
    apply stage y u (sq_pos_of_pos hw) (mul_pos (by norm_num) s.pos)
    exact (h u).evolution.at_radius hj.le (ht.le.trans hw'.ge)
      (by rw [ht]; exact hw'.le.trans ((r.step _ hj).1.trans (r.drift _ hj).2))
  let p (u) : CrossMedium s hG w := ⟨y.V u,y.symm u,Classical.choice (he' u)⟩
  refine ⟨⟨hj,hs.1,q,p,hq,fun _ => rfl,(fun u => hs.2 hw hu hπ hG _ (hq'' u)),
    ?_,hq',(fun u => amplitude (h u) (j+1) hj.le),?_⟩⟩
  · intro u
    exact hs.2 hw hu hπ hG _ (tape_cost i m r B c d a hn j fit good (j+1) hj hw hw'.ge u)
  · intro u
    rw [hq]
    let l := m.staged i r B c d a hn j j
    change ‖l.start.V u + l.U (fun _ => true) u - l.start.V u‖ ≤ 4*s.M/w^2
    rw [add_sub_cancel_left,hw']
    exact (h u).increment j hj'

namespace Crossing
variable {i m r B c hn j hG} (h : Crossing i m r B c hn j hG κ)

theorem jump (u) : (h.post u).U-(h.pre u).U =
    (m.staged i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j j).U (fun _ => true) u := by
  rw [h.after,h.before]
  let l := m.staged i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j j
  exact add_sub_cancel_left (l.start.V u) (l.U (fun _ => true) u)

theorem impact_cell (u) (k) :
    Impact (r.tiles j) k (h.post u) (h.pre u) (4*s.M) (stateCost (10*s.δ) κ) := by
  have hw : 0 < crossRadius r j := Real.sqrt_pos.mpr (r.pos _)
  have hu : crossRadius r j ≤ 1 := Real.sqrt_le_iff.mpr
    ⟨zero_le_one,by rw [one_pow]; exact r.unit _ h.valid.le⟩
  refine fixed_impact hw hu (mul_pos (by norm_num) s.pos) h.gap (h.last u) (h.first u)
    _ k (mul_nonneg (by norm_num) s.nonneg) (h.increment u) ?_
  intro f hf
  rw [h.jump]
  exact (insertion_cell i m r B c _ _ hn j k u f hf).1

theorem measurable (k) : Measurable (fun u => impact (r.tiles j) k (h.post u) (h.pre u)) :=
  impact_measurable _ k _ _ _ _
    (m.base_ref i r B c _ _ hn j (j+1)) (m.base_ref i r B c _ _ hn j j) h.after h.before

end Crossing
end Critical.Shield.Alarm.Mass
