import Critical.ContactArcInitial
import Critical.ContactArcRate
import Critical.ContactSurveyStop

/-! A continuation test before the threshold. In particular it need
not supply a first hitting point or a lower bound for the stopped
zero mode. The full history is only required in the no-hit case. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm


namespace Survey
variable {W φ q m} (d : Survey W φ q m L B)

def Before (K : ℝ) (X : Prop) (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
    (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hd : β ≤ 10*q.δ) (A : ℝ) : Prop :=
  let x := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
    h.good.2.1.1 r
  let past := fun j => ∀ i < j, a.trusted (law P : Measure (Space Ω)) i
  let F := m.track W φ q p r h
  (r.Below F A (r.k+1) → past r.k → X) ∧
  (∀ j < r.k, r.Below F A (j+1) → past j → d.active a j) ∧
  (∀ j (hj : j ≤ r.k) t (he : t ∈ r.arc j), r.Below F A j →
    (∀ y ∈ r.arc j, y < t → |F j y| < A) → |F j t| ≤ A + p.g^2 → past j →
      Nonempty ((m.physicalContact W φ q p r h (r.onArc hj he) ht hp hd).ArcMoments (Seed.product P)
        (m.atSection W φ q p r h (r.onArc hj he) ht hp hd) p.g K A))

def Scan (K J : ℝ) (p : Record.Point N L) (X : Prop) : Prop :=
  ∃ (r : Mesh q.setup N (micro (L+1) B p.i)) (A : ℝ),
    (J+(φ.exists_initialNoiseTest_scale.choose^2+J)/β)*p.g^2 < A ∧
    ∀ (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ), d.Before K X p r h ht hp hd A

theorem reaches (hT : TalentiSharpSobolev4) :
    ∀ᶠ N in atTop, ∀ (p : Record.Point N L) (K J : ℝ) {X : Prop},
      |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*β/1000 →
      |p.c-1| ≤ J*p.g^2/p.i.ε^2 → d.Scan K J p X → ¬ X → d.Reached K p := by
  classical
  obtain ⟨T,ht⟩ := d.tests.uniform hT d.high d.lower d.small
  filter_upwards [m.step_small W φ q,eventually_ge_atTop T,
    Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*(φ.radius+3)))] with N hu hN hr
  rintro p K J X hx hc ⟨r,A,ha,hh⟩ hfail
  refine ⟨hx,r,A,?_⟩
  intro h fit hp hd
  obtain ⟨pass,prior,bounds⟩ := hh h fit hp hd
  have he : Real.exp N = 1/p.i.ε := by
    exact (congrArg Real.exp p.size.length.symm).trans
      (Real.exp_log (one_div_pos.mpr p.i.positive))
  rw [he,lt_div_iff₀ p.i.positive,mul_comm] at hr
  have hD := φ.exists_initialNoiseTest_scale.choose_spec.2 _ p.i.positive hr
  have h₀ := m.initial_height W φ q p r h fit hp hd hD hc
  refine ⟨h₀.trans_lt ha,?_,prior,fun j hj _ hv => hu p r h fit hp hd hx j hj
    (hv j (Nat.lt_succ_self _)),bounds⟩
  by_contra hn
  have hb : r.Below (m.track W φ q p r h) A (r.k+1) :=
    fun l hl t h₁ => lt_of_not_ge (fun h₂ => hn ⟨l,Nat.le_of_lt_succ hl,t,h₁,h₂⟩)
  let x := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
    h.good.2.1.1 r
  have ho : a.Origin W φ (L+1) B :=
    ⟨N,p.i,p.c,x,p.G,matrixCube_of_upper p.symm p.cube,h.good.2.1.1,r,fit,h,hp,
      point_mass p.size.length p.mass,hx,rfl⟩
  apply hfail
  apply pass hb
  apply ht a ho (hN.trans_eq p.size.length.symm) r.k le_rfl
  intro j hj
  exact prior j hj (fun i hi => hb i (by omega))

end Survey
end Critical.Shield.Method
