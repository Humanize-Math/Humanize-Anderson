import Critical.AlarmResponse
import Critical.AlarmAmplitude
import Critical.LocalUpperPhysical
import Critical.LocalRefreshSample

/-! Running the cut chain on every finite input array, including
compactly completed ones. The comparison radius is any intermediate
time in the last retained interval. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200

open Readout Modes Seed Method
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

variable {β N τ n w δ : ℝ} {s : Setup β}
  (i : Cutoff) (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

theorem tape_cost (fit : Fits s N n m.width.B) (good : s.Good N n)
    (k : ℕ) (hk : k < r.k) {w : ℝ} (hw : 0 < w) (hl : r.t k ≤ w^2) (u : Tape j) :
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
        exact (r.increasing hl' (Nat.le_of_lt hk)).trans (hl.trans
          (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 2)))
      rw [Nat.cast_succ,add_mul,one_mul]
      intro ψ κ g h₁
      exact Decay.Prepared.add (ih (Nat.le_of_succ_le hl'))
        (Decay.layer p r hn b hn' hw l ht (fun _ => true) u) g h₁
  have hM := s.nonneg
  have hl := (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hk.le).trans r.count)
    (show 0 ≤ 64*s.M/n^2 by positivity)).trans fit.loss
  have hv : 0 ≤ heatCost := by unfold heatCost; positivity
  have hcost : (k:ℝ)*Decay.fee s.M n ≤ heatCost :=
    le_trans (le_of_eq (by unfold Decay.fee heatCost; ring))
      (mul_le_of_le_one_right hv hl)
  intro ψ κ g h₁
  exact Decay.Prepared.mono (hi k le_rfl) hcost g h₁

theorem snapshots {G : KineticMatrix} (hG : matrixCube G (1/8))
    (fit : Fits s N n m.width.B) (good : s.Good N n)
    (hp : Seed.Principal (matrixKinetic G hG))
    (hc : ∀ u, τ*‖(base i B c (matrixKinetic G hG) j).V u‖ ≤ 1/8)
    (hj : j < r.k) (hw : 0 < w) (hl : r.t j ≤ w^2) (hu : w^2 ≤ r.t (j+1)) :
    ∃ p : Tape j → Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) (10*s.δ),
      (∀ u, (p u).U = (m.startAt i r B c (matrixKinetic G hG)
        (matrixHeat G hG) hn j j).V u) ∧
      (∀ u, ‖(p u).U‖ ≤ s.potential/τ) ∧
      (∀ u, Decay.Prepared (p u).U w heatCost) := by
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  let b := base i B c d j
  let f := (m.replay r a j n).flow r hn b
  let y := m.startAt i r B c d a hn j j
  let h (u : Tape j) := f.run b u hp (hc u) good (m.replay_geometry i r B c d hn j hG fit rfl u)
  have he (u : Tape j) : y.A u = d.D + (y.V u).toLinearMap.comp UnitTorusDomain.subtype := by
    rw [Sample.A,show y.ref = d from m.base_ref i r B c d a hn j j]
  have hs (u : Tape j) :
      Nonempty (Stage a (d.D + (y.V u).toLinearMap.comp UnitTorusDomain.subtype) (w^2)
        (10*s.δ)) := by
    rw [← he u]
    have ht : (h u).t j = r.t j := f.time b j
    apply stage y u (sq_pos_of_pos hw) (mul_pos (by norm_num) s.pos)
    exact (h u).evolution.at_radius hj.le (ht.le.trans hl)
      (by rw [ht]; exact hu.trans (r.drift j hj).2)
  refine ⟨fun u => ⟨y.V u,y.symm u,Classical.choice (hs u)⟩,fun _ => rfl,
    fun u => amplitude (h u) j hj.le,?_⟩
  intro u ψ k H hk
  exact tape_cost i m r B c d a hn j fit good j hj hw hl u H hk

variable {a d} {Z : Type} [MeasurableSpace Z]

theorem snapshot_inverse {t : ℝ} {z : Z} (b : Sample Z) (p : Medium a d t δ)
    (hd : b.ref = d) (he : p.U = b.V z) :
    IsDomainInverse (Local.op a (b.A z) t) p.step.R := by
  rw [Sample.A,hd,← he]
  exact p.step.eqn

theorem snapshot_measurable {t : ℝ} (b : Sample Z) (p : Z → Medium a d t δ)
    (hd : b.ref = d) (he : ∀ z, (p z).U = b.V z) (u : UnitTorusL2) :
    Measurable (fun z => (p z).effective u) := by
  let R (z : Z) := (p z).step.R
  have hr : Measurable R := b.inverse_measurable (Screen.corr a t)
    (fun z => snapshot_inverse b (p z) hd (he z))
  have hm := measurable_operator_apply_random R
    (fun x => hr.apply_continuousLinearMap x) (b.meas u)
  simp only [Medium.effective,he]
  exact (b.meas u).neg.add (measurable_operator_apply_random b.V b.meas hm)


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)

theorem snapshot_match {t : ℝ} (p : Tape j → Medium a d t δ)
    (hu : ∀ u, (p u).U = (m.startAt i r B c d a hn j j).V u)
    (z : Space Ω) (b : Stage a ((m.live W φ i r B c d a hn j).start.A z) t δ) :
    let V := (m.live W φ i r B c d a hn j).start.V z;
    -V + V * b.R * V = (p (m.data W φ i r j z)).effective := by
  intro V
  let u := m.data W φ i r j z
  have he : (p u).U = V := by
    rw [hu]
    unfold V u
    cases j with
    | zero => rfl
    | succ k =>
      exact m.same_potential W φ i r B c d a hn (k+1) z k (Nat.le_succ k) (fun _ => true)
  have he' := snapshot_inverse (z := u) (m.startAt i r B c d a hn j j) (p u)
    (m.base_ref i r B c d a hn j j) (hu u)
  unfold u at he'
  rw [m.same_start W φ i r B c d a hn j j le_rfl z] at he'
  have hr : b.R = (p u).step.R := b.eqn.unique he'
  change -V + V*b.R*V = (p u).effective
  rw [Medium.effective,← he,hr]

end Critical.Shield.Alarm
