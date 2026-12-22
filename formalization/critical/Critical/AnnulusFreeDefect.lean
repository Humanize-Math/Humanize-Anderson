import Critical.AnnulusFreeUnheat

/-! Dimensionless pressure, heated tangent columns, and the two
screening insertion tests. The pressure ceiling uses the later
resolvent and depends only on the gap. -/
noncomputable section
namespace Critical.Tangent.GreenSum
open PAM4D FixedMass MeasureTheory RealAxis Trajectory.FirstContact
open scoped ENNReal FixedMass InnerProductSpace
local instance annularGPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 450000

variable {Ω : Type*} [MeasurableSpace Ω] {β : ℝ} (a b : Contact Ω β) (h : 2*b.S ≤ a.S)
  (D : UnitTorusOperator) (F T : Ω → UnitTorusOperator)

def earlier (b : Contact Ω β) :=
  torusFourierHeat (L:=1) (b.S/16) (by linarith only [b.positive])

def increase (z : Ω) := a.b.V z - b.b.V z

local notation "H" => earlier b
local notation "K" => a.a.shortGreen a.s

def warm (x : UnitTorus) (z : Ω) := pre H D (a.G z) (broad a h x)
def fixed (x : UnitTorus) := pre H D K (broad a h x)
def gcol (x : UnitTorus) (z : Ω) := a.G z (H (broad a h x))
def old (x : UnitTorus) (z : Ω) := H (warm a b h D x z) - increase a b z (gcol a b h x z)
def plain (x : UnitTorus) := H (fixed a b h D x)
def pressure (x : UnitTorus) (z : Ω) := b.S*‖branch H K (F z) (broad a h x)‖

def heatedR (y : UnitTorus) (z : Ω) := b.S^2*‖H (T z (H (warm a b h D y z)))‖
def heatedL (x : UnitTorus) (z : Ω) := b.S^2*‖H ((T z).adjoint (H (fixed a b h D x)))‖
def maskR (y : UnitTorus) (z : Ω) := b.S^3*‖increase a b z (T z (old a b h D y z))‖
def maskL (x : UnitTorus) (z : Ω) :=
  b.S^3*‖increase a b z ((T z).adjoint (H (warm a b h D x z)))‖

def difference (c : ℝ) (x y : UnitTorus) (z : Ω) :=
  ((a.S^3:ℝ):ℂ) * (((c^2:ℝ):ℂ) * (⟪old a b h D x z,T z (old a b h D y z)⟫_ℂ -
    ⟪plain a b h D x,T z (plain a b h D y)⟫_ℂ))

theorem defect_price {c Q : ℝ} (hc : |c| ≤ 1) (hd : ‖D‖ ≤ 4/b.S) (hs : a.S ≤ 1)
    (hk : roomCost β ≤ Q) (hr : a.S/b.S ≤ Q)
    (he : ∀ z, a.G z - K = K * F z * K)
    (x y : UnitTorus) (z : Ω) :
    ‖difference a b h D T c x y z‖ ≤ Q^3 *
      (4*Q*(pressure a b h F x z * heatedR a b h D T y z +
        pressure a b h F y z * heatedL a b h D T x z) +
        Q*(maskR a b h D T y z + maskL a b h D T x z)) := by
  have hh (u : UnitTorusL2) : H (K u) = K (H u) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    unfold earlier
    rw [torusFourierHeat_repr,HeatSymbol.shortGreen,torusFourierMultiplier_repr,
      torusFourierMultiplier_repr,torusFourierHeat_repr,mul_left_comm]
  have hx (u v : UnitTorusL2) : ⟪increase a b z u,v⟫_ℂ = ⟪u,increase a b z v⟫_ℂ := by
    rw [increase,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
      inner_sub_left,inner_sub_right,a.b.symm,b.b.symm]
  have h₁ (x : UnitTorus) : ‖gcol a b h x z‖ ≤ Q :=
    (later a z b.positive h hs x (F z) (he z)).1.trans hk
  have h₂ (x : UnitTorus) : H (warm a b h D x z) =
      old a b h D x z + increase a b z (gcol a b h x z) :=
    (sub_add_cancel _ _).symm
  have h₃ (x : UnitTorus) : ‖warm a b h D x z - fixed a b h D x‖ ≤
      4*(a.S/b.S)*‖branch H K (F z) (broad a h x)‖ :=
    pre_error H D (a.G z) K (F z) _ b.positive hd (a.data z).short hh (he z)
  exact majorize H (increase a b z) (T z) (real_heat _ _) hx (h₂ x) (h₂ y)
    b.positive a.positive hc hr (h₁ x) (h₁ y) (norm_nonneg _) (norm_nonneg _)
      (h₃ x) (h₃ y)

end Critical.Tangent.GreenSum
