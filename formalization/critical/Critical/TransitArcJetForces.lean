import Critical.TransitArcJetSpeed
import Critical.TransitArcJetTotal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcJetForcesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

variable {hu : β ≤ 1/100000000}

open Tangent
variable {b₀ : ℝ}

def Room.ArcSwitches (h : g.Room (-M,x,0)) (v : State) (y N σ b₀ C : ℝ) : Prop :=
  ∃ θ, Fit N M θ ∧
    let t := Tangent.Radii.radius N M θ 0
    let X := readingVelocity t x.2.1 v
    (∀ n ∈ Icc (g.grid.firstFace (Real.log t)) (g.grid.firstFace y),
      ∀ a ∈ g.grid.arc n, a ∈ Icc (Real.log t) y →
        ‖h.kineticForce t X n a‖ ≤ driftRate N σ (Real.log t) a) ∧
    ∀ n ∈ Ico (g.grid.firstFace (Real.log t)) (g.grid.firstFace y),
      ∀ hn : n < g.grid.k, h.MatchedSwitch hn (0,v,0) σ b₀ C

theorem Room.ArcSwitches.forces {h : g.Room (-M,b r,0)}
    (e : h.ArcSwitches (arcDirection b r l (σ • L)) y N σ b₀ C)
    (he : SwitchLaw W φ m B b₀ C M)
    (hi : MeanPath.Interior (g.sample (b r)) P R u) (hx : Trajectory.Body.Safe β J M (b r))
    (fr : g.FreeLevel (b r)) (q₀ : g.Shot y) (hy : y ≤ -β*M)
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hm : cellMassSpeed M N J σ b r)
    (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hj : J ≤ M) (hM : 800 ≤ M) :
    h.ArcForces (arcDirection b r l (σ • L)) y N σ := by
  obtain ⟨θ,p₁,hf⟩ := e
  let t := Tangent.Radii.radius N M θ 0
  let v := arcDirection b r l (σ • L)
  let X := readingVelocity t (b r).2.1 v
  have hh : h.data.g = (b r).2.1 := (values h.pos (b r) h.inside).2.1
  have hg : 0 < (b r).2.1 := h.data.g_positive.trans_eq hh
  have hg' : ‖(b r).2.1‖ ≤ 1 := by
    have hu := (h.plate_strength (plate_at_base hx) p₁).2.1
    rw [hh] at hu
    have hu' := hu.trans ((div_le_one g.pos).mpr (by linarith only [hM]))
    rw [Real.norm_eq_abs,abs_of_pos hg]
    nlinarith only [hu',sq_nonneg ((b r).2.1-1)]
  have he' : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
  refine ⟨θ,p₁,hf.1,he h X hi hx fr q₀ hy hg' p₁.positive.le p₁.low hs.le ?_ ?_⟩
  · rw [show forward t (b r).2.1 X = (0,v,0) from reading_forward (p₁.pos (Nat.zero_le _)) hg v]
    exact jet_speed p₁ hm hs hL hl (hj.trans he') (hM.trans he')
  intro n hn h₀
  rw [show forward t (b r).2.1 X = (0,v,0) from reading_forward (p₁.pos (Nat.zero_le _)) hg v]
  exact hf.2 n hn h₀

end Gauge
end Critical.Shield.Method.Vary
