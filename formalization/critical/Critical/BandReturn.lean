import Critical.Effective
import Critical.NodeReturn

/-! Spectral exclusion and insertion are applied to the very operators
used by the heat formula at the observation radius. -/
noncomputable section
namespace Critical.Record.Band
open PAM4D FixedMass Readout MeasureTheory Filter Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a : ℝ} (b : Band φ W N D ξ a)

abbrev atLayer (i : ℕ) := (b.layers.layer i).start

structure Heat (m : ℕ) (s : ℝ) where
  symbol : RealAxis.HeatSymbol
  ref : Kinetic
  principal : ref.D = symbol.D
  G : Ω × ℝ → Operator
  measurable : Measurable G
  inverse : ∀ ω, IsDomainInverse (symbol.screened s ((b.atLayer m).A ω)) (G ω)

namespace Heat
variable {b} {m : ℕ} {s : ℝ} (y : b.Heat m s)

def H : Modes.Sample (Ω × ℝ) :=
  y.symbol.effective s (b.atLayer m) y.G y.measurable y.inverse y.ref

def z (ω : Ω × ℝ) : RealAxis.Sample where
  A := (b.atLayer 0).A ω
  B := (b.atLayer m).A ω
  H := y.H.A ω
  DA := b.layers.start (Real.exp (-5*(ξ*N))) 0 ω
  DB := b.layers.start (Real.exp (-5*(ξ*N))) m ω
  DH := y.H.atDamping (Real.exp (-5*(ξ*N))) ω
  W := y.symbol.shortGreen s
  P := y.symbol.halfHeat s

def data (ω : Ω × ℝ) : RealAxis.HeatData (y.z ω) s where
  d := y.symbol
  short_mode := y.symbol.shortGreen_mode s
  heat_mode := y.symbol.halfHeat_mode s
  R := y.G ω
  screen := y.inverse ω
  effective f := by
    change y.ref.D f + -(y.symbol.F s ((y.G ω - y.symbol.shortGreen s)
      (y.symbol.F s (f:UnitTorusL2)))) = _
    rw [y.principal,← sub_eq_add_neg]
    rfl

theorem good (ω : Ω × ℝ) : RealAxis.Good (y.z ω) s (ξ*N) :=
  ⟨(b.atLayer 0).atDamping_spec _ (Real.exp_pos _) ω,
   (b.atLayer m).atDamping_spec _ (Real.exp_pos _) ω,
   y.H.atDamping_spec _ (Real.exp_pos _) ω,⟨y.data ω⟩⟩

theorem law_meas : Measurable (fun ω => kernel16 (y.z ω).DH) :=
  kernel16_continuous.measurable.comp (y.H.atDamping_measurable _)

theorem cost_meas : Measurable (fun ω => nuc ((y.z ω).DA - (y.z ω).DB)) :=
  (b.atLayer 0).atDamping_cost_measurable (b.atLayer m) _

theorem realB (ω : Ω × ℝ) (u : UnitTorusDomain) :
    (⟪(y.z ω).B u,(u:UnitTorusL2)⟫_ℂ).im = 0 :=
  Complex.conj_eq_iff_im.1 ((inner_conj_symm (𝕜 := ℂ) (u:UnitTorusL2)
    ((b.atLayer m).A ω u)).trans ((b.atLayer m).symmetric ω u u).symm)

variable {c : ℝ} {w : Schedule c} {r : Rates w.budget} {i : ℕ}
    {x : Band φ W (scale i) D r.t a}

def coupled (e : x.Heat m (-Real.log (w.r i))) (ha : r.t/2 ≤ a)
    (hb : 3*D ≤ r.B) (hc : 11 ≤ r.B)
    (q : x.layers.Prefix (Real.exp (-5*(r.t*scale i))) m
      (D*Real.exp (-7*(r.t*scale i)/2))) :
    Coupled Ω r i (x.p.law φ W) where
  a := a
  D := D
  spec := x.spec
  z := e.z
  rate := ha
  budget := hb
  size := hc
  my := e.law_meas
  mc := e.cost_meas
  valid ω hω := ⟨x.initial ω hω,e.good ω⟩
  realB ω _ := e.realB ω
  path := x.path q

end Heat
end Critical.Record.Band
