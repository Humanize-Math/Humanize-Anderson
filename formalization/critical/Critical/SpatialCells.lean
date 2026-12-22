import Critical.SpatialRecord
import Critical.SpatialScarcity

/-! A single exceptional set per admissible face controls the
operator on every test cell and for every smoothing time comparable
to the face time. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}

variable {c J : ℝ}

def CellControl (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J A c : ℝ) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ M : ℝ in atTop,
    ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
    a.i.length = M → Method.AdmissibleRecord W φ q m L B J a → Face a t j →
    Method.priorSafe a P j →
    Method.nearCap a P (A*a.i.variance) (coupling a.i.strength a.i.ε) j t →
    ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*M) ∧
      ∀ z ∉ E, ∀ y : Contact (Space Ω) β, y.a = a.a → y.b = a.pre j →
        y.S = Real.exp t^2 → CellTest y.a (y.G z) a.τ (Real.exp t) c K

theorem ScarceAt.cells (h : ScarceAt W₀ φ m L B J A)
    (hc : 0 < c) : CellControl W₀ φ m L B J A c := by
  obtain ⟨ξ,D,hi,hD,hT⟩ := top_heat (Space Ω) q.beta hc
  obtain ⟨γ,hγ,hs⟩ := h
  obtain ⟨o,ho⟩ := optics_at (Space Ω) q.beta hγ
  obtain ⟨p⟩ := threshold o q ξ
  obtain ⟨H,hH⟩ := hs (o.κ/6) o.γ p.d p.K (div_pos o.hk (by norm_num))
    o.hγ ho p.positive p.unit p.large
  refine ⟨cellCost o q D ξ H,cellCost_nn o q hD ξ H,?_⟩
  filter_upwards [hH,modest o q ξ H,face_large q.beta] with M hm hr hsm
  intro a j t he ha hf hp hu
  rw [← he] at hr hsm
  obtain ⟨G,hG,h⟩ := record_channel ha hf hsm
  obtain ⟨E,hE,hp',he'⟩ := hm he ha hf hp hu
  rw [he] at hp'
  refine ⟨E,hE,hp',?_⟩
  intro z hz y hs hb ht
  exact h.cell_test p hr hi.le hD (he' z hz) (freeze ha hf hs hb ht) hT

end Critical.Shield.Spatial
