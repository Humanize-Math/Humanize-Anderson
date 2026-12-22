import Critical.FastDropRead
import Critical.FastRestart

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastDropPairSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance fastDropPairOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open ProbabilityTheory
namespace Drop
variable {b f : ℝ → Modes.Sample Ω} {Q : Ω → Op} {r J E : ℝ}

def correction (b f : ℝ → Modes.Sample Ω) (z : Ω) (u : ℝ) :=
  (f u).V z - (b u).V z

def pair (b f : ℝ → Modes.Sample Ω) (r t : ℝ) (a : Coordinates.Kinetic) (z : Ω) :=
  loss (torusOperatorMode 1 0) (refSum t a 0) (reaction (b r) t a z)
    (reaction (f r) t a z) (correction b f z r)

def pairMark (b f : ℝ → Modes.Sample Ω) (r t : ℝ) (a L : Coordinates.Kinetic)
    (P Q : Ω → Op) (σ : ℝ) (z : Ω) :=
  lossMark (torusOperatorMode 1 0) (refSum t a 0) (reaction (b r) t a z)
    (reaction (f r) t a z) (screenJet t a L) (P z) (Q z) (correction b f z) r σ

theorem difference (h : Secure (b r) t a M) (g : Secure (f r) t a H)
    (ha : (b r).ref.D = (f r).ref.D) (z : Ω) :
    reaction (b r) t a z - reaction (f r) t a z =
      reaction (f r) t a z * correction b f z r * reaction (b r) t a z := by
  rw [← neg_sub,neg_eq_iff_eq_neg,← neg_mul,← mul_neg,
    correction,neg_sub]
  apply inverse_step (g.solve z).1 (h.solve z).1
  intro u
  change (b r).ref.D u + (b r).V z (u:E₀) + screen t a (u:E₀) =
    (f r).ref.D u + (f r).V z (u:E₀) + screen t a (u:E₀) +
    ((b r).V z-(f r).V z) (u:E₀)
  rw [ha,ContinuousLinearMap.sub_apply]
  abel

theorem transfer (h : ∀ᶠ u in 𝓝 r, Secure (b u) s a J)
    (g : ∀ᶠ u in 𝓝 r, Secure (b u) t a M)
    (hp : HasDerivAt (fun u => reaction (b u) s a z) (P z) r) :
    HasDerivAt (fun u => reaction (b u) t a z) (changeScreen (b r) s t a P z) r :=
  restart_tangent (A := fun u => (b u).A z)
    (h.mono fun _ hu => (hu.solve z).1) (g.mono fun _ hu => (hu.solve z).1) hp

structure Arc (b f : ℝ → Modes.Sample Ω) (r s t : ℝ) (a : Coordinates.Kinetic)
    (J M H : ℝ) : Prop where
  start : ∀ᶠ u in 𝓝 r, Secure (b u) s a J
  stop : ∀ᶠ u in 𝓝 r, Secure (b u) t a M
  after : ∀ᶠ u in 𝓝 r, Secure (f u) t a H
  principal : ∀ᶠ u in 𝓝 r, (b u).ref.D = (f u).ref.D
  continuous : ∀ z, ContinuousAt (correction b f z) r

theorem Arc.project (h : Arc b f r s t a J M H)
    (hq : Mark Q) (L : Coordinates.Kinetic) (σ : ℝ)
    (hp : HasDerivAt (fun u => reaction (b u) s a z) (P z) r)
    (hu : HasDerivAt (fun u => reaction (f u) t a z) (Q z) r) :
    ordinary (f r) t a 0 z - ordinary (b r) t a 0 z = pair b f r t a z ∧
    observed (f r) t a L Q σ z -
      observed (b r) t a L (changeScreen (b r) s t a P) σ z =
      pairMark b f r t a L (changeScreen (b r) s t a P) Q σ z := by
  have he : ∀ᶠ u in 𝓝 r, reaction (b u) t a z - reaction (f u) t a z =
      reaction (f u) t a z * correction b f z u * reaction (b u) t a z := by
    filter_upwards [h.stop,h.after,h.principal] with u hb hf ha
    exact difference hb hf ha z
  have g := h.after.self_of_nhds
  exact ⟨unmarked he.self_of_nhds (g.symmetric z) _ _,
    marked he (h.continuous z) (transfer h.start h.stop hp) hu (g.symmetric z)
      (jet_symm g.positive g.small L) (hq.symmetric z) _ _ _⟩

end Drop
end Critical.LinearFlow.Meter

