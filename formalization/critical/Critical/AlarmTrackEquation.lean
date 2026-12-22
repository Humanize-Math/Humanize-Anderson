import Critical.AlarmFiniteTesting

/-! Running the finite identity on the recorded mesh, counted backwards
from the observation. Subtraction on natural numbers saturates at the
earliest layer, hence the later terms of a finite mesh vanish exactly. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {ω : Space Ω}

namespace Track
variable (x : Track v ω) (d : ℕ)

theorem Hamiltonian : (x.level d).A = (v.p.pre (v.j-d)).A ω := by
  cases d with
  | zero => rfl
  | succ d => exact x.sample d

def medium : Medium v.p.a (v.p.pre (v.j-d)).ref (x.level d).s (10*q.setup.δ) where
  U := (v.p.pre (v.j-d)).V ω
  symm := (v.p.pre (v.j-d)).symm ω
  step := by
    change Stage v.p.a ((v.p.pre (v.j-d)).A ω) _ _
    rw [← x.Hamiltonian]
    exact (x.level d).stage

theorem principal (h : v.p.Origin W φ L B) (d : ℕ) :
    (v.p.pre (v.j-d)).ref.D = v.p.a.D := by
  obtain ⟨G,hG,hk,ha⟩ := h.reference (v.j-d)
  rw [ha,hk,matrixKinetic_eq_heat]

def u (f : EuclideanRealL2) : UnitTorusDomain :=
  ⟨(x.level d).output f,(x.level d).stage.eqn.inDomain _⟩

def l (f : EuclideanRealL2) :=
  Screen.corr v.p.a (x.level d).s ((x.u d f):UnitTorusL2)

def cell (i : ℕ) (f : EuclideanRealL2) :=
  ((x.medium (d+i)).U - (x.medium (d+i+1)).U) ((x.u d f):UnitTorusL2)

theorem sum_cell (j : ℕ) (f : EuclideanRealL2) :
    (x.medium (d+j)).U (x.u d f) + (∑ i ∈ Finset.range j, x.cell d i f) =
      (x.medium d).U (x.u d f) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ,← ih,cell,ContinuousLinearMap.sub_apply,
      ← Nat.add_assoc]
    abel

theorem solve (h : v.p.Origin W φ L B) (j : ℕ) (f : EuclideanRealL2) :
    (v.p.pre (v.j-(d+j))).ref.D (x.u d f) + (x.medium (d+j)).U (x.u d f) +
      (∑ i ∈ Finset.range j, x.cell d i f) + x.l d f =
      ((v.time⁻¹:ℝ):ℂ) • (v.site.window ω).view.adjoint f := by
  rw [add_assoc _ _ (∑ i ∈ _, _),x.sum_cell,principal h,← principal h d]
  have hi : Local.op v.p.a (x.level d).A (x.level d).s (x.u d f) =
      ((v.time⁻¹:ℝ):ℂ) • (v.site.window ω).view.adjoint f :=
    (x.level d).stage.eqn.apply_inverse _
  rw [x.Hamiltonian] at hi
  exact hi

theorem equation (h : v.p.Origin W φ L B) (j : ℕ) (f : EuclideanRealL2)
    (k : UnitTorusL2) :
    let u := x.u d f
    let r := (x.level (d+j)).s
    let p := x.medium (d+j)
    let w := v.site.window ω
    v.time*(⟪k,v.p.a.D u⟫_ℂ).re + v.time*(⟪k,x.l d f⟫_ℂ).re =
      (⟪k,w.view.adjoint f⟫_ℂ).re -
        (∑ i ∈ Finset.range j, v.time*(⟪p.state k,x.cell d i f⟫_ℂ).re) +
      v.time*(⟪k,p.effective (Mass.heat v.p.a r u)⟫_ℂ).re +
      (⟪p.state k-k,w.view.adjoint f - (v.time:ℂ) • x.l d f⟫_ℂ).re := by
  have he := (x.medium (d+j)).split (principal h _) k (x.u d f)
    ((v.site.window ω).view.adjoint f) (x.l d f) (fun i => x.cell d i f) j
    (v.p.r.pos (v.j+1)) (x.solve d h j f)
  rw [principal h] at he
  exact he

end Track
end Critical.Shield.Alarm

