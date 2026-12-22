import Critical.JointHighProfiles
import Critical.AlarmMorrey
import Critical.AlarmMorreyRegular

/-! The screened inverse on a frozen arc solves the strong equation
with the actual pre-insertion sample. Lower bounds hold at every
smaller positive radius, including below the first mesh point. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K : ℝ} {p : Course (Space Ω) m}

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
    (h : Run U ω k D δ H) {s : ℝ} (hs : 0 < s) (j : ℕ) (hj : j ≤ k)
    (hu : s ≤ (1+10*δ/2)*h.t j) :
    Screen.Lower h.a (Screen.form ((U j).start.A ω)) s (10*δ) := by
  induction j with
  | zero =>
    rcases le_total s (h.t 0) with hh|hh
    · exact prehistory h hs hh
    · exact h.evolution.at_radius hj hh hu
  | succ j ih =>
    rcases le_total s (h.t (j+1)) with hh|hh
    · intro u
      exact (ih (Nat.le_of_succ_le hj) (hh.trans (h.times j hj).2) u).trans
        (add_le_add (h.evolution.increase (Nat.le_succ j) hj u) le_rfl)
    · exact h.evolution.at_radius hj hh hu

private theorem preceding (h : p.Origin W φ L B) (ω : Space Ω) (j : ℕ) (hj : j ≤ p.r.k) {s : ℝ} (hs : 0 < s)
    (hu : s ≤ (1+10*q.setup.δ/2)*p.r.t j) :
    Screen.Lower p.a (Screen.form ((p.pre j).A ω)) s (10*q.setup.δ) := by
  obtain ⟨N,i,c,x,G,hG,hn,r,fit,start,hp,hm,_,rfl⟩ := h
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  let a := matrixHeat G hG
  let f := (m.rule W r a ⌊i.length⌋₊).flow r hn d
  let run := f.run d ω hp (start.clipped hm _ _) start.good
    (m.geometry W r hG hn d fit rfl (seed_commutes φ (Seed.copy W 0) B i c _) ω)
  apply throughout run hs j hj
  rw [show run.t j = r.t j from f.time d j]
  exact hu


theorem Valid.lower (h : b.Valid W φ L B J rates e K)
    (ω : Space Ω) {s : ℝ} (hs : 0 < s) (hu : s ≤ radiusTime b.x) :
    Screen.Lower b.a.a (Screen.form ((b.a.pre b.j).A ω)) s (10*q.setup.δ) := by
  apply preceding h.record.origin ω b.j h.level hs
  have he := (b.a.r.onArc h.level h.arc).after
  change (Real.exp (- -b.x))^2 ≤ _ at he
  rw [neg_neg] at he
  exact hu.trans he

theorem Valid.solve (h : b.Valid W φ L B J rates e K) (ω : Space Ω) :
    IsDomainInverse (Local.op b.a.a ((b.a.pre b.j).A ω) (radiusTime b.x)) (b.inverse ω) := by
  obtain ⟨G,hG,hk,ha⟩ := h.record.origin.reference b.j
  have hd : (b.a.pre b.j).ref.D = b.a.a.D := by rw [hk,ha,matrixKinetic_eq_heat]
  have hi : IsDomainInverse b.a.a.D (b.a.pre b.j).ref.G := by
    rw [← hd]
    exact (b.a.pre b.j).ref.inv
  have hp := Mass.pos b.x
  have hh := h.lower ω hp le_rfl
  obtain ⟨y⟩ := stage _ _ hp (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos) hh
  have hm := Mass.inverse b.a.a hi (t := radiusTime b.x)
  have he (u) : Local.op b.a.a ((b.a.pre b.j).A ω) (radiusTime b.x) u =
      Local.op b.a.a b.a.a.D (radiusTime b.x) u + (b.a.pre b.j).V ω (u:UnitTorusL2) := by
    rw [Local.op_apply,Local.op_apply,Sample.apply,hd,add_right_comm]
  have hc := (Mass.frozen hm y.eqn he).2
  have hg := Contact.screened_expansion hm y.eqn he
  rw [inverse,courseField,arcPotential,hc,← hg,add_sub_cancel]
  exact y.eqn

def Valid.domain (h : b.Valid W φ L B J rates e K) (ω : Space Ω) :
    Stage b.a.a ((b.a.pre b.j).A ω) (radiusTime b.x) (10*q.setup.δ) :=
  ⟨Mass.pos b.x,h.lower ω (Mass.pos b.x) le_rfl,(b.a.pre b.j).symmetric ω,b.inverse ω,h.solve ω⟩

theorem Valid.real (h : b.Valid W φ L B J rates e K) (ω : Space Ω)
    (u v : UnitTorusL2) : ⟪b.inverse ω u,v⟫_ℂ = ⟪u,b.inverse ω v⟫_ℂ :=
  let d : Medium b.a.a (b.a.pre b.j).ref (radiusTime b.x) (10*q.setup.δ) :=
    ⟨(b.a.pre b.j).V ω,(b.a.pre b.j).symm ω,h.domain ω⟩
  d.R_symm u v

end PointCut.Look
end Critical.Shield.Method
