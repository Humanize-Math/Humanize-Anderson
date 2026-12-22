import Critical.ClockCharacterMesh

/-! Local tests with no discontinuity conditions. The jumps are paid on the screened field. -/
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

structure SmoothSource (r : b.Retained) (F V : ℕ → ℝ → ℝ) (M η ω l u : ℝ) : Prop where
  start : |F 0 (r.logRadius 0)| ≤ M/2*Stable.weight η ω l u (r.logRadius 0)
  flow : ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)), t < u →
    |V j t| ≤ M/8*Stable.weight η ω l u t

variable {N c : ℝ}

def SmoothSources {C D K δ : ℝ} {G : KineticMatrix} (p : Trim r G κ C D N K δ) : Prop :=
  p.u ≤ r.logRadius (r.k+1) ∧
  ∀ k, SmoothSource r (Stable.pairValue r G k) (Stable.pairCost r G k)
      (C/1600) (1/(N^(1/16:ℝ))^23) p.ω p.l p.u ∧
    (∀ i m, SmoothSource r (Stable.axisValueAt r G (direction i m) k)
      (Stable.axisCost r G (direction i m) k) (C/1600) (1/(N^(1/16:ℝ))^23) p.ω p.l p.u) ∧
    SmoothSource r (Stable.thirdValue r G k) (Stable.thirdCost r G k)
      (C/40) (modeFloor N) p.ω p.l p.u

theorem PeelControl.smooth_profiles (h : PeelControl W φ q m L B J rates e) (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → b.p.i.length ≤ 2*N → N ≤ b.p.N → b.p.N ≤ 2*N →
      ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {C D K δ : ℝ} {G : KineticMatrix} {r : b.Retained} (p : Trim r G κ C D N K δ),
        256 ≤ C → 2*(|rates.L| *(2*Real.pi)^2) ≤ C → p.ω ≤ 1 →
        (∀ i j, G i j = G j i) → matrixCube G (1/32) →
        SmoothSources p → FourierProfiles p := by
  filter_upwards [h.sources (scope := scope) hb d, h.switches (scope := scope) hb d]
    with N hp hj
  intro b hl hu hM hM' hv C D K δ G r p hC hk hw hs hG hf
  have hg := abs_le.mp (TwoLoop.Return.det_control (by norm_num) le_rfl hG)
  have he (j) (h : j < r.k) := hj b hl hv r j h p.cube hs
    (by linarith only [hg])
  apply hp b hl hu hM hM' hv p hC hk hw hs hG
  refine ⟨hf.1,?_,?_⟩
  · intro k
    obtain ⟨h₁,h₂,_⟩ := hf.2 k
    refine ⟨⟨h₁.start,fun j hj _ => (he j hj).pair k,h₁.flow⟩,?_⟩
    intro i m
    exact ⟨(h₂ i m).start,fun j hj _ => (he j hj).axis k i m,(h₂ i m).flow⟩
  · intro k
    have hh := (hf.2 k).2.2
    exact ⟨hh.start,fun j hj _ => (he j hj).cubic k,hh.flow⟩

end Critical.Shield.Method
