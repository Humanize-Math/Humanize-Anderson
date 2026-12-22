import Critical.CollarShape
import Critical.CollarPartition

/-! Spectral radii do not enter these support identities. All bands
are measured in a single smooth distance coordinate. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
abbrev Radius := UnitTorus → ℝ
variable {q : Radius} {a b k : ℝ} {u v : UnitTorusDomain}

def Low (q : Radius) (a : ℝ) (u : UnitTorusL2) :=
  ∀ᵐ x ∂(volume : Measure UnitTorus), a < q x → u x = 0

def High (q : Radius) (a : ℝ) (u : UnitTorusL2) :=
  ∀ᵐ x ∂(volume : Measure UnitTorus), q x < a → u x = 0

def Separate (A : Readout.Hamiltonian) (q : Radius) (a b : ℝ) :=
  ∀ u v : UnitTorusDomain, Low q a u → High q b v → ⟪A u,(v:UnitTorusL2)⟫_ℂ = 0

namespace Shape
variable (p : Shape k)

theorem ae (u : UnitTorusDomain) :
    ∀ᵐ x ∂(volume : Measure UnitTorus), (p.cut u:UnitTorusL2) x = (p.θ x:ℂ)*(u:UnitTorusL2) x :=
  torusMultiplication_coe (complexify p.θ) (u:UnitTorusL2)

theorem remainder (u : UnitTorusDomain) :
    ∀ᵐ x ∂(volume : Measure UnitTorus), ((u-p.cut u:UnitTorusDomain):UnitTorusL2) x =
      (1-(p.θ x:ℂ))*(u:UnitTorusL2) x := by
  filter_upwards [p.ae u,Lp.coeFn_sub (u:UnitTorusL2) (p.cut u:UnitTorusL2)] with x he hf
  rw [Submodule.coe_sub,hf,Pi.sub_apply,he,sub_mul,one_mul]

theorem low (h : ∀ x, b < q x → p.θ x = 0) (u : UnitTorusDomain) :
    Low q b (p.cut u) := by
  filter_upwards [p.ae u] with x he hx
  rw [he,h x hx,Complex.ofReal_zero,zero_mul]

theorem high (h : ∀ x, q x < a → p.θ x = 0) (u : UnitTorusDomain) :
    High q a (p.cut u) := by
  filter_upwards [p.ae u] with x he hx
  rw [he,h x hx,Complex.ofReal_zero,zero_mul]

theorem low_diff (h : ∀ x, b < q x → p.θ x = 1) (u : UnitTorusDomain) :
    Low q b (u-p.cut u:UnitTorusDomain) := by
  filter_upwards [p.remainder u] with x he hx
  rw [he,h x hx,Complex.ofReal_one,sub_self,zero_mul]

theorem high_diff (h : ∀ x, q x < a → p.θ x = 1) (u : UnitTorusDomain) :
    High q a (u-p.cut u:UnitTorusDomain) := by
  filter_upwards [p.remainder u] with x he hx
  rw [he,h x hx,Complex.ofReal_one,sub_self,zero_mul]

theorem absorb (r : Shape k) (h : ∀ x, p.θ x = 0 ∨ r.θ x = 1) (u : UnitTorusDomain) :
    p.cut (r.cut u) = p.cut u := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [p.ae (r.cut u),r.ae u,p.ae u] with x he hf hg
  rw [he,hf,hg]
  rcases h x with hx|hx <;> simp [hx]

end Shape
end Critical.Collar
