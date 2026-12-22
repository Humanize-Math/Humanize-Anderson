import PaperAlignment.PrefixThermalTails
import Critical.MeanCourse

/-! The shorter window and the original scalar estimates are tracked
separately. Their thresholds and their exponents need not agree. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance shortBoxFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


local notation "μ₀" => (law P : Measure (Space Ω))


variable [ζ₀ : PrefixWidth]

structure ThermalRange extends TailRange where
  internal : TailRange
  low : internal.z ≤ 1

def PeelPoints_σ {β : ℝ} {s : Setup β} {m : Method s} (a : Course (Space Ω) m)
    (P : ProbabilityMeasure Ω) (j : ℕ) (t f z₁ K c : ℝ) :=
  OffBall.Source.SmallPoints (supply P) (courseField a j t) (Force.short_time t)
    (Real.exp t) a.i.length (roughThreshold f a.i.length 4) z₁ K c

def PeelControl_σ (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates) (e : ThermalRange) :
    Prop :=
  ∀ K > 0, ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    let g := coupling a.i.strength a.i.ε
    let A := rates.height φ β J * g^2
    ∀ j ≤ a.r.k, ∀ t ∈ a.r.arc j, nearCap a P A g j t → priorSafe a P j →
      LowOrders a P j t g rates ∧ PeelPoints a P j t e.internal.f e.internal.z K e.internal.c ∧
        PeelPoints_σ a P j t e.f e.z K e.c

structure MeanUpTo_σ (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ)
    (x K : ℝ) (r : ThermalRange) : Prop where
  base : MeanUpTo a P j x K r.internal
  points : ∀ i ≤ j, ∀ t ∈ a.r.arc i, t ≤ x → PeelPoints_σ a P i t r.f r.z K r.c

variable {r₀ : ThermalRange} {i j : ℕ} {x y : ℝ}

theorem MeanUpTo_σ.mono {k : ℝ} (h : MeanUpTo_σ a P j x K r₀) (hk : k ≤ K) :
    MeanUpTo_σ a P j x k r₀ := by
  refine ⟨h.base.mono hk,?_⟩
  intro i hi y hy hyx z hz u b hd
  exact h.points i hi y hy hyx z hz u b (hd.trans (mul_le_mul_of_nonneg_right hk (by positivity)))

theorem MeanUpTo_σ.advance (ho : b.p.Origin W φ L B)
    (hh : MeanUpTo_σ b.p P b.j y K r₀) :
    (full b).Peel_σ r₀.f r₀.z K r₀.c y := by
  intro i hi x hx hxy
  have hf := hh.points i hi x (scan_arc hi hx) hxy
  rw [PeelPoints_σ,track_field (full b) ho hi hx] at hf
  exact hf

theorem MeanPath.restrict_σ (h : MeanUpTo_σ a P j x K r₀) (hi : i ≤ j) (hy : y ≤ x) :
    MeanUpTo_σ a P i y K r₀ :=
  ⟨MeanPath.restrict h.base hi hy,
    fun l hl s hs hu => h.points l (hl.trans hi) s hs (hu.trans hy)⟩

end Critical.Shield.Method
