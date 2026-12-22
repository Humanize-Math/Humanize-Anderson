import Critical.CollarLayout

noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcGreenInnerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L K : ℝ} {f k : UnitTorusL2}
  {u v : UnitTorusDomain}


variable {q : Radius} {E : Set UnitTorus} {D : ℝ} {a b : ℝ}

def Inside (A B : Readout.Hamiltonian) (q : Radius) : Prop :=
  ∀ u : UnitTorusDomain, Low q 8 u → A u = B u

variable (hi : Inside A B q)
  (ha : ∀ u v : UnitTorusDomain, ⟪A u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),A v⟫_ℂ)
  (hb : ∀ u v : UnitTorusDomain, ⟪B u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),B v⟫_ℂ)

include hi in
theorem Inside.separate (hr : Propagation B q) (hl : a ≤ 8) (hs : a+1 ≤ b) :
    Separate A q a b := by
  intro u v hu hv
  rw [hi u (hu.mono fun _ h h' => h (hl.trans_lt h'))]
  exact hr _ _ hs _ _ hu hv

include hi ha hb in
theorem Inside.interior (p : Shape L) (hp : ∀ x, 8 < q x → p.θ x = 0)
    (h : Regular B p.cut t D) : Regular A p.cut t D := by
  intro u
  refine le_trans (le_of_eq ?_) (h u)
  rw [defect,defect,hi _ (p.low hp u),ha u,hb u,hi _ (p.low hp _)]

include hi ha hb in
theorem Inside.exterior (p : Shape L) (hp : ∀ x, 8 < q x → p.θ x = 1)
    (h : Regular B p.cut t D) : Regular A p.cut t D := by
  intro u
  refine le_trans (le_of_eq ?_) (h u)
  have he := hi _ (p.low_diff hp u)
  have hf := hi _ (p.low_diff hp (p.cut u))
  have h₁ := congrArg (fun v => (⟪v,(p.cut u:UnitTorusL2)⟫_ℂ).re) he
  have h₂ := congrArg (fun v => (⟪(u:UnitTorusL2),v⟫_ℂ).re) hf
  simp only [map_sub,inner_sub_left,inner_sub_right,Complex.sub_re,← ha,← hb] at h₁ h₂
  apply congrArg (t * ·)
  unfold defect
  linarith only [h₁,h₂]

end Critical.Collar
