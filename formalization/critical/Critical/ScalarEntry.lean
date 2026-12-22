import Critical.ScalarPlan
import Critical.ScalarPrefix

/-! The two parts of the readout share the same lifted probability
space, the same stopping index and the same terminal layer. -/
noncomputable section
namespace Critical.Readout
open PAM4D FixedMass MeasureTheory Readout Modes Finset
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 510000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {c L : ℝ} {i : ℕ}

structure EarlyEntry (d : LocalPlan c) (p : Record.Point (scale i) L)
    (x : p.Layers φ W d.C d.s.β) where
  m : ℕ
  stop : m ≤ x.k
  gap : d.δ ≤ x.δ
  matrix : matrixCube p.G ((10*d.δ)/256)
  count : x.loss.K ≤ d.loss.K
  evolution : ∀ ω, ∃ h : Run x.layer ω x.k x.D x.δ x.B,
    h.a = reference p ∧
    (h.t m ≤ (d.s.r i)^2 ∧ (d.s.r i)^2 ≤ (1+10*x.δ/2)*h.t m) ∧
    (h.t x.k ≤ (d.s.d i)^2 ∧ (d.s.d i)^2 ≤ (1+10*x.δ/2)*h.t x.k)
  sites : ∀ l < m, ∀ t ∈ Set.Icc (0:ℝ) 1,
    d.loss.Local (d.sigma i) d.s.b (scale i) (x.layer l).t
      (traceMean (normalProduct P : Measure (Ω × ℝ))
        (((x.layer l).layer (normalProduct P : Measure (Ω × ℝ))).level.Y (scale i)))
      (siteMean (normalProduct P : Measure (Ω × ℝ)) (x.inverse (d.sigma i) l)) t

structure LateEntry (d : LocalPlan c) (p : Record.Point (scale i) L)
    (x : p.Layers φ W d.C d.s.β) (m : ℕ) (record : ℝ) : Prop where
  value : record = -((d.s.β*scale i)^(1/4:ℝ))*(((d.s.data i).K⁻¹)^2 *
    ((∫ ω, observation d.s i (x.layer x.k).start.A 0 0 ω
      ∂(normalProduct P : Measure (Ω × ℝ))) - (d.s.data i).K))
  cells : ∀ j ∈ range d.s.n, ∀ k ∈ range d.s.n,
    ∀ l, m ≤ l → l < x.k → ∃ q : ActiveRadius d.s.β (scale i),
    ∀ t ∈ Set.Icc (0:ℝ) 1, Nonempty (MaskedCell d.activity i q
      (maskedMean d.s i (normalProduct P) x l (j+1) (k+1)) t)


variable {d : LocalPlan c} {p : Record.Point (scale i) L}
  {x : p.Layers φ W d.C d.s.β} {record : ℝ}

def EarlyEntry.finish (h : EarlyEntry d p x) (t : LateEntry d p x h.m record) :
    LocalReading d p x record :=
  ⟨h.m,h.stop,h.gap,h.matrix,h.count,h.evolution,h.sites,t.value,t.cells⟩

end Critical.Readout
