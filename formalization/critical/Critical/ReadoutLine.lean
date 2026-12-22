import Critical.Coercive

/-! The two grids of §14. Both directions use an actual operator
pencil. Only its three exterior families of lines are needed. In
particular, the real inverse of the partially inserted operator at
node (0,0) is never required. -/
noncomputable section
namespace Critical.Readout
open FixedMass PAM4D MeasureTheory Finset
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

open Classical in
def resolved (A : Hamiltonian) : Operator :=
  if h : ∃ S, IsDomainInverse A S then h.choose else 0

theorem Entrance.resolved_spec {T : Hamiltonian} {M : ℝ} (h : Entrance T M) :
    IsDomainInverse T (resolved T) ∧ ‖resolved T‖ ≤ M := by
  obtain ⟨S,hs,hb⟩ := h.solve
  have he : ∃ S, IsDomainInverse T S := ⟨S,hs⟩
  rw [resolved,dif_pos he,he.choose_spec.unique hs]
  exact ⟨hs,hb⟩

def grid (p : Data) (h : ℝ) (A : Hamiltonian) (j k : ℕ) : Hamiltonian :=
  A + ((p.P * p.W j * p.P + (k:ℂ) • scalarStep h).toLinearMap.comp UnitTorusDomain.subtype)

theorem grid_apply (p : Data) (h : ℝ) (A : Hamiltonian) (j k : ℕ) (u : UnitTorusDomain) :
    grid p h A j k u = A u + ((p.P*p.W j*p.P) u + (k:ℂ) • scalarStep h u) := rfl

theorem grid_zero (p : Data) (h : ℝ) (A : Hamiltonian) (j : ℕ) (u : UnitTorusDomain) :
    grid p h A j 0 u = A u + (p.P*p.W j*p.P) u := by simp [grid_apply]

theorem grid_aux (p : Data) (h : ℝ) (A : Hamiltonian) (j k : ℕ) (u : UnitTorusDomain) :
    grid p h A j (k+1) u = grid p h A j k u + scalarStep h u := by
  rw [grid_apply,grid_apply,Nat.cast_succ,add_smul,one_smul,add_assoc,add_assoc]

theorem grid_final (p : Data) (h : ℝ) (A : Hamiltonian) (j : ℕ) (u : UnitTorusDomain) :
    grid p h A (j+1) 0 u = grid p h A j 0 u + localStep p u := by
  have hw : p.W (j+1) = p.W j + scalarStep p.m := by
    simp only [Data.W,scalarStep,Nat.cast_succ,add_mul,one_mul,Complex.ofReal_add,add_smul]
    abel
  rw [grid_zero,grid_zero,hw,mul_add,add_mul,ContinuousLinearMap.add_apply,localStep,add_assoc]

variable {Ω : Type*} [MeasurableSpace Ω] (p : Data) (h M : ℝ)
    (A : Ω → Hamiltonian)

def nodes (j k : ℕ) (ω : Ω) := resolved (grid p h (A ω) j k)

/-- Only a form estimate against a positive reference and scalar
measurability enter. All inverses and norm bounds are conclusions. -/
structure ControlLine (j : ℕ) : Prop where
  regular : ∀ k ≤ p.n, ∀ ω, Nonempty (Entrance (grid p h (A ω) j k) M)
  measurable : ∀ k ≤ p.n, Measurable (fun ω => entry p.e (nodes p h A j k ω))

structure EndLine : Prop where
  regular : ∀ j ≤ p.n, ∀ ω, Nonempty (Entrance (grid p h (A ω) j 0) M)
  measurable : ∀ j ≤ p.n, Measurable (fun ω => entry p.e (nodes p h A j 0 ω))

variable {p h M A}
theorem ControlLine.line {j : ℕ} (u : ControlLine p h M A j) :
    DampedLine p (scalarStep h) M (nodes p h A j) where
  measurable := u.measurable
  bound k hk ω := (u.regular k hk ω).some.resolved_spec.2
  inverses ω := ⟨grid p h (A ω) j,fun k hk =>
    (u.regular k hk ω).some.resolved_spec.1,fun k _ => grid_aux p h (A ω) j k⟩

theorem EndLine.line (u : EndLine p h M A) :
    DampedLine p (localStep p) M (fun j => nodes p h A j 0) where
  measurable := u.measurable
  bound j hj ω := (u.regular j hj ω).some.resolved_spec.2
  inverses ω := ⟨fun j => grid p h (A ω) j 0,fun j hj =>
    (u.regular j hj ω).some.resolved_spec.1,fun j _ => grid_final p h (A ω) j⟩

end Critical.Readout
