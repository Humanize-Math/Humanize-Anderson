import Critical.AlarmMorreyGap
import Critical.AlarmTrackEquation
import Critical.MaskPaintMoment

/-! The selected prefix has a gap at every smaller positive time, also
below the first mesh point, and an explicit accumulated kernel cost. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}

private theorem prehistory {Z : Type} [MeasurableSpace Z] {cells : ℕ → ℕ}
    {U : ∀ i, CutLayer Z (cells i)} {ω : Z} {k : ℕ} {D δ H : ℝ}
    (h : Run U ω k D δ H) {s : ℝ} (hs : 0 < s) (h₁ : s ≤ h.τ) :
    Screen.Lower h.a (Screen.form ((U 0).start.A ω)) s (10*δ) := by
  intro u
  have hv : ‖(U 0).start.V ω‖ ≤ (1/8)/s := (le_div_iff₀ hs).mpr
    ((mul_comm _ _).trans_le ((mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans h.clipped))
  have he : 10*δ/s ≤ (2/3)*((1/2)/s) - (1/8)/s := by
    rw [← mul_div_assoc,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [h.small]) hs.le
  refine (mul_le_mul_of_nonneg_right he (Screen.mass_nn _)).trans ?_
  have hi : 1/2*(⟪bareDomainOperator 1 u,(u:UnitTorusL2)⟫_ℂ).re -
      ‖(U 0).start.V ω‖ * Screen.mass u ≤ Screen.form ((U 0).start.A ω) u :=
    h.evolution.kinetic u
  unfold Screen.level
  unfold Screen.mass at hi ⊢
  linarith only [Screen.initial_free hs h.reference u,hi,Screen.corr_pos h.a hs u,
    mul_le_mul_of_nonneg_right hv (sq_nonneg ‖(u:UnitTorusL2)‖)]

private theorem throughout {Z : Type} [MeasurableSpace Z] {cells : ℕ → ℕ}
    {U : ∀ i, CutLayer Z (cells i)} {ω : Z} {k : ℕ} {D δ H : ℝ}
    (h : Run U ω k D δ H) {s : ℝ} (hs : 0 < s) (j : ℕ) (hj : j < k)
    (hu : s ≤ h.t (j+1)) :
    Screen.Lower h.a (Screen.form ((U j).start.A ω)) s (10*δ) := by
  induction j with
  | zero =>
    rcases le_total s (h.t 0) with hh|hh
    · exact prehistory h hs hh
    · exact h.evolution.at_radius hj.le hh (hu.trans (h.times 0 hj).2)
  | succ j ih =>
    rcases le_total s (h.t (j+1)) with hh|hh
    · intro u
      exact (ih (Nat.lt_of_succ_lt hj) hh u).trans
        (add_le_add (h.evolution.increase (Nat.le_succ j) hj.le u) le_rfl)
    · exact h.evolution.at_radius hj.le hh (hu.trans (h.times _ hj).2)

namespace Course
variable (p : Course (Space Ω) m)

def toll := (p.r.k:ℝ)*(64*q.setup.M/(⌊p.i.length⌋₊:ℝ)^2)

theorem toll_nonneg : 0 ≤ p.toll := by
  have := q.setup.nonneg
  unfold toll
  positivity

namespace Origin
variable {p} (h : p.Origin W φ L B)
include h

theorem preceding (ω : Space Ω) (j : ℕ) (hj : j < p.r.k) {s : ℝ} (hs : 0 < s)
    (hu : s ≤ p.r.t (j+1)) :
    Screen.Lower p.a (Screen.form ((p.pre j).A ω)) s (10*q.setup.δ) := by
  obtain ⟨N,i,c,x,G,hG,hn,r,fit,start,hp,hm,_,rfl⟩ := h
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  let a := matrixHeat G hG
  let f := (m.rule W r a ⌊i.length⌋₊).flow r hn d
  let run := f.run d ω hp (start.clipped hm _ _) start.good
    (m.geometry W r hG hn d fit rfl (seed_commutes φ (Seed.copy W 0) B i c _) ω)
  exact throughout run hs j hj hu

theorem decomposed (ω : Space Ω) (j : ℕ) (hj : j ≤ p.r.k) :
    Morrey.Decomposed ((p.pre j).A ω) p.toll := by
  obtain ⟨N,i,c,x,G,hG,hn,r,_,_,_,_,_,rfl⟩ := h
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  let a := matrixHeat G hG
  let w := m.rule W r a ⌊i.length⌋₊
  let g := ((w.flow r hn d).before d j)
  refine ⟨G,hG,d.V ω,g.V ω - d.V ω,seed_commutes φ (Seed.copy W 0) B i c _ ω,
    ((w.paint r hn d).accumulated r hn d j ω).mono ?_,?_,?_⟩
  · have := q.setup.nonneg
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)
  · intro u v
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right,
      g.symm ω,d.symm ω]
  · intro u
    change g.A ω u = _
    have hd : g.ref = matrixKinetic G hG := w.principal r hn d j
    rw [Sample.apply,hd,ContinuousLinearMap.sub_apply]
    abel

end Origin
end Course

namespace Track
variable {v : Visit (law P : Measure (Space Ω)) scope} {ω : Space Ω}
    (x : Track v ω) (d : ℕ)

theorem decomposed (h : v.p.Origin W φ L B) :
    Morrey.Decomposed (x.level d).A v.p.toll := by
  rw [x.Hamiltonian]
  exact h.decomposed ω _ ((Nat.sub_le _ _).trans v.inside.le)

theorem preceding (h : v.p.Origin W φ L B) {s : ℝ} (hs : 0 < s) (hu : s ≤ (x.level d).s) :
    Screen.Lower v.p.a (Screen.form (x.level d).A) s (10*q.setup.δ) := by
  rw [x.Hamiltonian]
  apply h.preceding _ _ ((Nat.sub_le _ _).trans_lt v.inside) hs
  cases d with
  | zero => exact hu
  | succ d => rwa [level,x.time] at hu

end Track
end Critical.Shield.Alarm

