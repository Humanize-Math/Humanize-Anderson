import Critical.ClockBirthScan
import Critical.ClockCharacterGenerator

/-! The conditions left to check are the costs on the open arcs. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}


open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference

variable {N δ : ℝ}

def Velocity (r : b.Retained) (V : ℕ → ℝ → ℝ) (M η ω l u : ℝ) : Prop :=
  ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)), t < u →
    |V j t| ≤ M/8*Stable.weight η ω l u t

def Velocities {C D K δ : ℝ} {G : KineticMatrix} (p : Trim r G κ C D N K δ) : Prop :=
  p.u ≤ r.logRadius (r.k+1) ∧ 2*δ*Real.log N ≤ p.ω*(p.l-r.logRadius 0) ∧
  ∀ k, Velocity r (Stable.pairCost r G k)
      (C/1600) (1/(N^(1/16:ℝ))^23) p.ω p.l p.u ∧
    (∀ i m, Velocity r (Stable.axisCost r G (direction i m) k)
      (C/1600) (1/(N^(1/16:ℝ))^23) p.ω p.l p.u) ∧
    Velocity r (Stable.thirdCost r G k) (C/40) (modeFloor N) p.ω p.l p.u

theorem PeelControl.velocity_sources (h : PeelControl W φ q m L B J rates e) (hb : 0 < B)
    (d : Family m) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → b.p.i.length ≤ 2*N →
      ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {C D K : ℝ} {G : KineticMatrix} {r : b.Retained} (p : Trim r G κ C D N K δ),
        256 ≤ C → 2*(|rates.L| *(2*Real.pi)^2) ≤ C → capAmount rates φ β J ≤ C/2*p.ω →
        (∀ i j, G i j = G j i) → matrixCube G (1/32) →
        Velocities p → LocalSources p := by
  filter_upwards [h.smooth_sources (scope:=scope) hb d, h.first_radius (scope:=scope) hb d hδ]
    with N hp hj
  intro b hl hu hv C D K G r p hC hk hcap hs hG hf
  apply hp b hl hv p hs hG
  refine ⟨hf.1,?_⟩
  intro k
  obtain ⟨h₁,h₂,h₃⟩ := hj b hl hu hv p hC hk hcap hs hG hf.2.1 k
  obtain ⟨e₁,e₂,e₃⟩ := hf.2.2 k
  exact ⟨⟨h₁,e₁⟩,fun i l => ⟨h₂ i l,e₂ i l⟩,⟨h₃,e₃⟩⟩

end Critical.Shield.Method

