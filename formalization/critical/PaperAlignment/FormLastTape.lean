import Critical.AlarmTapeCost

/-! Running the cut chain on every finite input array, including
compactly completed ones. The comparison radius is any intermediate
time in the last retained interval. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance closedTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200

open Readout Modes Seed Method
local instance closedTapeSec : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

variable {β N τ n w δ : ℝ} {s : Setup β}
  (i : Cutoff) (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

theorem last_tape_cost (fit : Fits s N n m.width.B) (good : s.Good N n)
    (k : ℕ) (hk : k ≤ r.k) {w : ℝ} (hw : 0 < w) (hl : r.t k ≤ w^2) (u : Tape j) :
    Decay.Prepared ((m.startAt i r B c d a hn j k).V u)
      w heatCost := by
  let p := (m.replay r a j n).paint r hn (base i B c d j)
  let b := base i B c d j
  have hn' : 2 ≤ n := by
    have hh := good.2.1.2.1.trans (mul_le_mul_of_nonneg_right s.small (sq_nonneg _))
    nlinarith only [hh,hn]
  have hi (l : ℕ) (hl' : l ≤ k) :
      Decay.Prepared (((p.flow r hn).before b l).V u) w ((l:ℝ)*Decay.fee s.M n) := by
    induction l with
    | zero =>
      rw [Flow.before,Nat.cast_zero,zero_mul]
      exact Decay.Prepared.locality (fun ψ => base_commutes i B c d j u
        (unitTorusExponentialWeight ψ))
    | succ l ih =>
      have ht : r.t (l+1) ≤ 2*w^2 := by
        exact (r.increasing hl' hk).trans (hl.trans
          (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 2)))
      rw [Nat.cast_succ,add_mul,one_mul]
      intro ψ κ g h₁
      exact Decay.Prepared.add (ih (Nat.le_of_succ_le hl'))
        (Decay.layer p r hn b hn' hw l ht (fun _ => true) u) g h₁
  have hM := s.nonneg
  have hl := (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hk).trans r.count)
    (show 0 ≤ 64*s.M/n^2 by positivity)).trans fit.loss
  have hv : 0 ≤ heatCost := by unfold heatCost; positivity
  have hcost : (k:ℝ)*Decay.fee s.M n ≤ heatCost :=
    le_trans (le_of_eq (by unfold Decay.fee heatCost; ring))
      (mul_le_of_le_one_right hv hl)
  intro ψ κ g h₁
  exact Decay.Prepared.mono (hi k le_rfl) hcost g h₁

theorem last_snapshots {G : KineticMatrix} (hG : matrixCube G (1/8))
    (fit : Fits s N n m.width.B) (good : s.Good N n)
    (hp : Seed.Principal (matrixKinetic G hG))
    (hc : ∀ u, τ*‖(base i B c (matrixKinetic G hG) j).V u‖ ≤ 1/8)
    (hj : j < r.k) (hw : 0 < w) (hl : r.t (j+1) ≤ w^2) (hu : w^2 ≤ (1+10*s.δ/2)*r.t (j+1)) :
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
    have ht : (h u).t (j+1) = r.t (j+1) := f.time b (j+1)
    apply stage y u (sq_pos_of_pos hw) (mul_pos (by norm_num) s.pos)
    exact (h u).evolution.at_radius hj (ht.le.trans hl)
      (by rw [ht]; exact hu)
  refine ⟨fun u => ⟨y.V u,y.symm u,Classical.choice (hs u)⟩,fun _ => rfl,
    fun u => amplitude (h u) (j+1) hj,?_⟩
  intro u ψ k H hk
  exact last_tape_cost i m r B c d a hn j fit good (j+1) hj hw hl u H hk

end Critical.Shield.Alarm
