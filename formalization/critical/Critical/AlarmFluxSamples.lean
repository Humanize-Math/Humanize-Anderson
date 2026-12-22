import Critical.AlarmFlux

/-! The marked multiplier is the square of the state map, with
the adjoint on the left. The two measured quantities on a raw
sample are therefore pairings of the same logarithmic flow. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set Mass
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxRecDepth 3400
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {b : Visit (law P : Measure (Space Ω)) scope} {j : ℕ} {u x y : ℝ}

namespace Flux


theorem factor {A D : Hamiltonian} {R T U : UnitTorusOperator}
    (hk : IsDomainInverse D T) (hr : IsDomainInverse A R)
    (hu : ∀ u, A u = D u + U (u:UnitTorusL2)) :
    1 + effectivePotential T (-U) * T = 1 - U*R ∧
    1 + T * effectivePotential T (-U) = 1 - R*U := by
  have h₁ := inverse_step (H := U) hk hr hu
  have h₂ : T-R = R*U*T := by
    have hh := inverse_step (H := -U) hr hk (fun u => by
      rw [hu,ContinuousLinearMap.neg_apply,add_neg_cancel_right])
    rw [mul_neg,neg_mul] at hh
    exact (neg_sub _ _).symm.trans ((congrArg Neg.neg hh).trans (neg_neg _))
  rw [(Mass.frozen hk hr hu).2]
  constructor
  · rw [add_mul,neg_mul,mul_assoc U R U,mul_assoc U (R*U) T,← h₂,mul_sub]
    abel
  · rw [mul_add,mul_neg,← mul_assoc,← mul_assoc,← h₁,sub_mul]
    abel

def medium {ω : Space Ω} (p : Stage b.p.a ((b.p.pre j).A ω) (radiusTime x) (10*q.setup.δ)) :
    Medium b.p.a (b.p.pre j).ref (radiusTime x) (10*q.setup.δ) where
  U := (b.p.pre j).V ω
  symm := (b.p.pre j).symm ω
  step := p

theorem factors (hr : b.p.Origin W φ L B) {ω : Space Ω}
    (p : Stage b.p.a ((b.p.pre j).A ω) (radiusTime x) (10*q.setup.δ)) :
    1 + field b j false x ω * K b x = 1 - (b.p.pre j).V ω*p.R ∧
    1 + K b x * field b j false x ω = 1 - p.R*(b.p.pre j).V ω := by
  apply factor (base hr j x) p.eqn
  intro u
  change (b.p.pre j).ref.D u + (b.p.pre j).V ω (u:UnitTorusL2) +
      Screen.corr b.p.a (radiusTime x) (u:UnitTorusL2) =
    (b.p.pre j).ref.D u + Screen.corr b.p.a (radiusTime x) (u:UnitTorusL2) +
      (b.p.pre j).V ω (u:UnitTorusL2)
  rw [add_right_comm]

theorem state_pair (hr : b.p.Origin W φ L B) {ω : Space Ω}
    (p : Stage b.p.a ((b.p.pre j).A ω) (radiusTime x) (10*q.setup.δ)) (u v : UnitTorusL2) :
    ⟪u, field b j true x ω v⟫_ℂ = ⟪(medium p).state u, (medium p).state v⟫_ℂ := by
  change ⟪u, ((1 + field b j false x ω * K b x) * (1 + K b x * field b j false x ω)) v⟫_ℂ = _
  rw [(factors hr p).1,(factors hr p).2]
  change ⟪u,(medium p).state v - (medium p).U ((medium p).step.R ((medium p).state v))⟫_ℂ =
    ⟪u - (medium p).step.R ((medium p).U u),(medium p).state v⟫_ℂ
  rw [inner_sub_left,inner_sub_right,(medium p).R_symm,(medium p).symm]

theorem symmetric (hr : b.p.Origin W φ L B) (hj : j ≤ b.j)
    (hx : x ∈ Icc (tick b j) (tick b (j+1))) (ω : Space Ω)
    (mode : Bool) (u v : UnitTorusL2) :
    ⟪field b j mode x ω u,v⟫_ℂ = ⟪u,field b j mode x ω v⟫_ℂ := by
  obtain ⟨p⟩ := gap hr hj hx ω
  cases mode
  · rw [(compatible hr p).2]
    exact (medium p).symm_eff u v
  · rw [← inner_conj_symm, state_pair hr p, state_pair hr p, inner_conj_symm]

def input (b : Visit (law P : Measure (Space Ω)) scope) (d : ℕ) {α : ℝ} (ha : 0 < α)
    (ω : Space Ω) (f : EuclideanRealL2) :=
  b.heatAt d ha ((b.site.window ω).view.adjoint f)

theorem final_field (hr : b.p.Origin W φ L B) (d : ℕ) (ω : Space Ω) :
    field b (b.j-d) false (tick b (b.j-d+1)) ω = b.effAt d ω := by
  have hj : b.j-d ≤ b.j := Nat.sub_le _ _
  obtain ⟨p⟩ := gap hr hj ⟨ordered hj,le_rfl⟩ ω
  rw [(compatible hr p).2,Visit.effAt]
  rw [b.inverseAt_eq d (stamp b _) p]

theorem observed (hr : b.p.Origin W φ L B) (d : ℕ) {α : ℝ} (ha : 0 < α)
    (ω : Space Ω) (f g : EuclideanRealL2) :
    ⟪b.observedAt d ha ω f,g⟫_ℝ =
      b.time * (⟪input b d ha ω g,field b (b.j-d) false (tick b (b.j-d+1)) ω
        (input b d ha ω f)⟫_ℂ).re := by
  rw [final_field hr d ω,real_inner_comm,Visit.observedAt]
  change ⟪g,(b.site.window ω).view (b.time • b.heatAt d ha
      (b.effAt d ω (input b d ha ω f)))⟫_ℝ = _
  rw [← ContinuousLinearMap.adjoint_inner_left,real_inner_smul_right,
    real_pair,Visit.heatAt,← terminalSmoothing_inner_symmetric]
  rfl

theorem marked (hr : b.p.Origin W φ L B) (d : ℕ) {α : ℝ} (ha : 0 < α)
    (ω : Space Ω) (f : EuclideanRealL2) :
    b.markedAt d ha f ω =
      (⟪input b d ha ω f,field b (b.j-d) true (tick b (b.j-d+1)) ω
        (input b d ha ω f)⟫_ℂ).re := by
  have hj : b.j-d ≤ b.j := Nat.sub_le _ _
  obtain ⟨p⟩ := gap hr hj ⟨ordered hj,le_rfl⟩ ω
  rw [state_pair hr p, ← real_pair,real_inner_self_eq_norm_sq,Visit.markedAt]
  rw [b.inverseAt_eq d (stamp b _) p]
  rfl

theorem retained (hr : b.p.Origin W φ L B) (r : b.Retained) (ω : Space Ω) :
    field b r.k false (Real.log (Real.sqrt b.cut)) ω = r.effective ω := by
  rw [← r.log_last,← r.final_field r.k le_rfl]
  exact (r.frozen_field hr.regular le_rfl (principal hr r.k)
    ⟨r.ordered _ le_rfl,le_rfl⟩ ω).2

end Flux
end Critical.Shield.Alarm

