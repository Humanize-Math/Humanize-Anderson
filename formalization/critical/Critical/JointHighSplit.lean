import Critical.JointHighVanish

/-! Exact two-radius identity at the observation and the earlier
screening radius, with the entire change of potential kept as one
operator acting on the later inverse. -/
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
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}

namespace Journey
variable (a : Journey v W φ L B J rates e K)
    (ω : ℕ → Space Ω)

include a in
theorem earlier (n d : ℕ) : (v n).prev d < (v n).j := by
  have hh := a.positive n
  unfold prev
  omega

include a in
theorem earlier_mesh (n d : ℕ) : (v n).prev d < (v n).a.r.k :=
  (a.earlier n d).trans_le (a.valid n).level

include a in
theorem prior (n d : ℕ) : (v n).pastTime d ≤ 1 :=
  (v n).a.r.unit _ (a.earlier_mesh n d)

def medium (p : ℕ × ℕ) : Medium (v p.2).a.a ((v p.2).a.pre ((v p.2).prev p.1)).ref
    ((v p.2).pastTime p.1) (10*q.setup.δ) :=
  let b := v p.2
  let k := b.prev p.1
  let z := ω p.2
  let hk := a.earlier_mesh p.2 p.1
  let D := b.a.pre k
  let step := Classical.choice (stage D z (show 0 < b.pastTime p.1 from b.a.r.pos _)
    (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
    ((a.valid p.2).record.origin.regular.gap k hk _ (b.a.r.step k hk).1 le_rfl z))
  ⟨D.V z,D.symm z,step⟩

include a in
theorem principal (n i : ℕ) :
    ((v n).a.pre i).ref.D = (v n).a.a.D := by
  obtain ⟨G,hG,hk,ha⟩ := (a.valid n).record.origin.reference i
  rw [hk,ha,matrixKinetic_eq_heat]

theorem screened (p : ℕ × ℕ) :
    let b := v p.2
    let d := p.1
    let u := b.a.pre (b.prev d)
    (a.medium ω p).effective =
      effectivePotential (Mass.green b.a.a (b.pastTime d)) (-u.V (ω p.2)) := by
  intro b d u
  have hd : u.ref.D = b.a.a.D := a.principal _ _
  have hi : IsDomainInverse b.a.a.D u.ref.G := by rw [← hd]; exact u.ref.inv
  have he (y) : Local.op b.a.a (u.A (ω p.2)) (b.pastTime d) y =
      Local.op b.a.a b.a.a.D (b.pastTime d) y + u.V (ω p.2) (y:UnitTorusL2) := by
    rw [Local.op_apply,Local.op_apply,Sample.apply,hd,add_right_comm]
  exact (Mass.frozen (Mass.inverse b.a.a hi (t := b.pastTime d))
    (a.medium ω p).step.eqn he).2.symm

def lifted (k : RareWeakPDETest) (p : ℕ × ℕ) :=
  (a.medium ω p).state ((a.testing ω).test k p)

def drift (k : RareWeakPDETest) (p : ℕ × ℕ) :=
  a.lifted ω k p - (a.testing ω).test k p

def forcing (b : Look Ω m) (z : Space Ω) (f : EuclideanRealL2) :=
  (b.window z).view.adjoint f -
    ((radiusTime b.x:ℝ):ℂ) • Screen.corr b.a.a (radiusTime b.x) (b.solution z f)

def bulk (k : RareWeakPDETest) (f : EuclideanRealL2) (p : ℕ × ℕ) :=
  let b := v p.2
  radiusTime b.x * (⟪(a.testing ω).test k p,(a.medium ω p).effective
    (Mass.heat b.a.a (b.pastTime p.1) (b.solution (ω p.2) f))⟫_ℂ).re

def moved (k : RareWeakPDETest) (f : EuclideanRealL2) (p : ℕ × ℕ) :=
  let b := v p.2
  let z := ω p.2
  ⟪a.lifted ω k p,radiusTime b.x • b.added p.1 z (b.solution z f)⟫_ℝ

def loss (k : RareWeakPDETest) (f : EuclideanRealL2) (p : ℕ × ℕ) :=
  ⟪a.drift ω k p,forcing (v p.2) (ω p.2) f⟫_ℝ

theorem split (k : RareWeakPDETest) (f : EuclideanRealL2) (p : ℕ × ℕ) :
    (v p.2).product (ω p.2) f ((a.testing ω).test k p) =
      a.bulk ω k f p + a.loss ω k f p - a.moved ω k f p := by
  let b := v p.2
  let z := ω p.2
  let w := b.window z
  let t := radiusTime b.x
  let u := (a.valid p.2).response z f
  let y := (a.testing ω).test k p
  let r := a.medium ω p
  let l := Screen.corr b.a.a t (u:UnitTorusL2)
  let Y (_ : ℕ) := b.added p.1 z (u:UnitTorusL2)
  have he : ((b.a.pre (b.prev p.1)).ref.D u) + r.U u +
      (∑ i ∈ Finset.range 1, Y i) + l = ((t⁻¹:ℝ):ℂ) • w.view.adjoint f := by
    have hi : Local.op b.a.a ((b.a.pre b.j).A z) t u =
        ((t⁻¹:ℝ):ℂ) • w.view.adjoint f := ((a.valid p.2).solve z).apply_inverse _
    rw [Local.op_apply,Sample.apply,a.principal] at hi
    rw [a.principal,Finset.sum_range_one]
    change b.a.a.D u + (b.a.pre (b.prev p.1)).V z u +
      ((b.a.pre b.j).V z u - (b.a.pre (b.prev p.1)).V z u) + l = _
    rw [add_assoc _ ((b.a.pre (b.prev p.1)).V z u),add_sub_cancel]
    exact hi
  have hh := r.split (a.principal _ _) y u (w.view.adjoint f) l Y 1 (Mass.pos b.x) he
  rw [Finset.sum_range_one,a.principal] at hh
  have ht := (a.valid p.2).test z f y
  have hx : t*(⟪y,b.a.a.D u⟫_ℂ).re + t*(⟪y,l⟫_ℂ).re =
      (⟪y,w.view.adjoint f⟫_ℂ).re + b.product z f y := ht
  rw [hx] at hh
  rw [moved,real_inner_smul_right,real_pair,loss,real_pair]
  have hu : b.product z f y = t*(⟪y,r.effective (Mass.heat b.a.a (b.pastTime p.1) u)⟫_ℂ).re +
      (⟪r.state y-y, w.view.adjoint f - (t:ℂ) • l⟫_ℂ).re -
        t*(⟪r.state y,Y 0⟫_ℂ).re := by
    linarith only [hh]
  dsimp only [bulk, drift, lifted, forcing]
  rw [(a.valid p.2).solution_eq]
  exact hu

end Journey
end PointCut.Look
end Critical.Shield.Method
