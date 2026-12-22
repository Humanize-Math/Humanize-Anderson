import Critical.TransitArcLegJensen

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegCondSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {F G : (ℕ → Ω) → E₀} {t w A B K D κ R : ℝ} {b : Seed.Cover w}
local notation "ν₀" => Seed.product P

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
local notation "μ₀" => (Seed.product P : Measure (ℕ → Ω))
variable {f : Fin b.n → (ℕ → Ω) → E₀}

open RealAxis
variable {a₀ : HeatSymbol} {a L : Coordinates.Kinetic} {s η σ N Z : ℝ}
  {p : Seed.Cover (Real.sqrt t)} {d : Modes.Sample (ℕ → Ω)} {Q : (ℕ → Ω) → Op}

variable {i j : Fin b.n} {r : ℝ} {hr : 0 < r}

local notation "μ₂" => (Measure.prod μ₀ μ₀)

open Shield.Method
open scoped ScoreNoise
variable {S : Set UnitTorus}
local notation "vol₀" => (volume : Measure UnitTorus)

variable {T : localNoise univ → Op}



open Tangent.Even.Pieces

variable [StandardBorelSpace Ω] {x y : UnitTorus}

theorem cond_kernel {α : Type} {m : MeasurableSpace α} [m₀ : MeasurableSpace α]
    [StandardBorelSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {U : α → Op}
    (hm : m ≤ m₀) (hi : Integrable U μ) (hr : 0 < r) (p : UnitTorus × UnitTorus) :
    (fun z => physicalHeatSmoothedKernel hr ((μ[U|m]) z) p) =ᵐ[μ]
      μ[fun z => physicalHeatSmoothedKernel hr (U z) p | m] := by
  let L := kernelEval hr p
  have hh : Integrable (fun z => physicalHeatSmoothedKernel hr (U z) p) μ :=
    L.integrable_comp hi
  filter_upwards [condExp_ae_eq_integral_condExpKernel hm hi,
    condExp_ae_eq_integral_condExpKernel hm hh,hi.condExpKernel_ae (m:=m)] with z hz ht he
  rw [hz,ht]
  exact (L.integral_comp_comm he).symm

def localMean (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (S : Set UnitTorus) (Q : (ℕ → Ω) → Op) :=
  (μ₀)[Q | (rawInfo W S).space]

theorem PointFourth.localMean_bound
    (h : PointFourth μ₀ hr Q x y w A) (hi : Integrable Q μ₀)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (S : Set UnitTorus) :
    PointFourth μ₀ hr (localMean W S Q) x y w A := by
  intro l m hl hm
  have hh := Twin.saved_complex (h l m hl hm) (by decide) (rawInfo W S).le
  have he := cond_kernel (rawInfo W S).le hi hr (l,m)
  exact hh.major (hh.measured.congr he.symm) (he.mono fun _ hz => (congrArg norm hz).le)

theorem PointFourth.local_difference
    (h : PointFourth (Twin.law μ₀ (rawInfo W S).le) hr (fun v => Q v.1 - Q v.2) x y w A)
    (hi : Integrable Q μ₀) :
    PointFourth μ₀ hr (Q-localMean W S Q) x y w A := by
  intro l m hl hm
  let L := kernelEval hr (l,m)
  have he := cond_kernel (rawInfo W S).le hi hr (l,m)
  have hh : Bound (Twin.law μ₀ (rawInfo W S).le) 4 (fun v => L (Q v.1) - L (Q v.2)) A := by
    simp_rw [← map_sub]
    exact h l m hl hm
  have hu := Twin.residual_complex (X:=fun z => L (Q z)) hh (by decide) (L.integrable_comp hi)
  have hv : (fun z => physicalHeatSmoothedKernel hr ((Q-localMean W S Q) z) (l,m)) =ᵐ[μ₀]
      (fun z => L (Q z) - ((μ₀)[fun z => L (Q z) | (rawInfo W S).space]) z) := by
    filter_upwards [he] with z hz
    change L (Q z-localMean W S Q z) = _
    rw [map_sub]
    exact congrArg (L (Q z) - ·) hz
  exact hu.major (hu.measured.congr hv.symm) (hv.mono fun _ hz => (congrArg norm hz).le)

end Critical.LinearFlow.Meter
