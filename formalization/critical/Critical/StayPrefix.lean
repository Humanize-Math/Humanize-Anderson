import Critical.StayCoer
import Critical.Effective
import Critical.MaskedDamping

/-! Reconstruction at the reached radius from the prefix gap.
The two inverses use one screened operator and one kinetic matrix. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Readout RealAxis
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

structure Contact (Ω : Type*) [MeasurableSpace Ω] (δ : ℝ) where
  s : ℝ
  b : Modes.Sample Ω
  a : HeatSymbol
  principal : b.ref.D = a.D
  pos : 0 < δ
  gap : ∀ x (u : UnitTorusDomain), δ*‖(u:UnitTorusL2)‖^2 ≤
    HeatSymbol.time s*(⟪a.screened s (b.A x) u,(u:UnitTorusL2)⟫_ℂ).re

def contactBound (δ : ℝ) := 2/δ*(1+gapCost δ)

theorem contactBound_pos {δ : ℝ} (hd : 0 < δ) : 0 < contactBound δ := by
  have hh := gapCost_pos δ
  unfold contactBound
  positivity

namespace Contact
variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)

def S := HeatSymbol.time y.s
def P := y.a.halfHeat y.s

theorem positive : 0 < y.S := HeatSymbol.time_pos _

def T (x : Ω) := y.a.screened y.s (y.b.A x)

theorem solve (x : Ω) : ∃ G, IsDomainInverse (y.T x) G ∧ ‖G‖ ≤ y.S/δ := by
  apply y.b.solve x (y.a.L y.s) (div_pos y.positive y.pos)
  intro u
  rw [div_mul_eq_mul_div,le_div_iff₀ y.pos,mul_comm _ δ]
  exact y.gap x u

def G (x : Ω) := (y.solve x).choose

theorem inverse (x : Ω) : IsDomainInverse (y.T x) (y.G x) :=
  (y.solve x).choose_spec.1

theorem measurable : Measurable y.G := y.b.inverse_measurable (y.a.L y.s) y.inverse

def d : Modes.Sample Ω := y.a.effective y.s y.b y.G y.measurable y.inverse y.b.ref

def z (x : Ω) : RealAxis.Sample where
  A := y.b.A x
  B := y.b.A x
  H := y.d.A x
  DA := y.b.atDamping 1 x
  DB := y.b.atDamping 1 x
  DH := y.d.atDamping 1 x
  W := y.a.shortGreen y.s
  P := y.P

def data (x : Ω) : HeatData (y.z x) y.s where
  d := y.a
  short_mode := y.a.shortGreen_mode y.s
  heat_mode := y.a.halfHeat_mode y.s
  R := y.G x
  screen := y.inverse x
  effective f := by
    change y.b.ref.D f + -(y.a.F y.s ((y.G x - y.a.shortGreen y.s)
      (y.a.F y.s (f:UnitTorusL2)))) = _
    rw [y.principal,← sub_eq_add_neg]
    rfl

theorem realB (x : Ω) (u : UnitTorusDomain) :
    (⟪y.b.A x u,(u:UnitTorusL2)⟫_ℂ).im = 0 :=
  Complex.conj_eq_iff_im.1 ((inner_conj_symm (𝕜 := ℂ) (u:UnitTorusL2)
    (y.b.A x u)).trans (y.b.symmetric x u u).symm)

theorem heat {η : ℝ} (hη : 0 < η) (hs : y.S*η ≤ 1) (x : Ω) :
    ∃ X, IsDomainInverse (heatDamp (y.b.A x) y.P (Complex.I*(η:ℂ))) X ∧
      ‖X‖ ≤ contactBound δ/η :=
  (y.data x).heatDamp_inverse y.pos hη hs (y.realB x) (y.gap x)

end Contact
end Critical.Trajectory.FirstContact
