import PaperAlignment.CommonSiteFloor

/-! Interior sites have spare room in both nondegeneracy inequalities. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSiteContactFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Reset
variable {c₀ : Contact (Space Ω) β}

theorem site_prepared (hl : A ≤ M) (hu : M ≤ (⌊A⌋₊:ℝ)+1)
    (hf : Face (g.rolling M x) t i) (hy : Solution (g.rolling M x) i t c₀) :
    PreparedEntry c₀ t := by
  have ht : c₀.S = Real.exp t^2 := by rw [←hy.time]; rfl
  let p := g.rollingPoint M x
  have hn := g.rolling_good.2.1.1
  let d := Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic
  let f := (m.rule W g.grid (Readout.reference p) ⌊A⌋₊).paint g.grid hn d
  refine ⟨p.G,matrixCube_of_upper p.symm p.cube,hy.symbol,ht,fun z => ?_⟩
  rw [hy.phase]
  intro ψ k h hg
  exact Shield.Spatial.prepare (q := q) f g.grid hn d z hf.bound g.width.loss (Real.exp_pos _)
    ((div_le_self (g.grid.pos _).le (one_le_pow₀ (rolling_schedule g x hl hu).one)).trans
      (Shield.Spatial.face_times hf).1) (Decay.initial φ (Seed.copy W 0) B p.i p.c _ z (Real.exp t)) h hg

theorem site_contact (hx : Trajectory.Body.Safe β J M x)
    (hl : A ≤ M) (hu : M ≤ (⌊A⌋₊:ℝ)+1) (ht : g.Shot t) :
    ∃ c : Contact (Space Ω) β, c.a.ω = matrixSymbol (G x) ∧ c.b = g.frozenSample M x t ∧
      -c.s = t ∧ PreparedEntry c t := by
  obtain ⟨c,hc⟩ := rolling_solution g hx hl hu ht.bound ht.arc
  refine ⟨c,?_,hc.phase,hc.time,site_prepared hl hu ⟨ht.bound,ht.arc⟩ hc⟩
  rw [hc.symbol]
  have h₀ : (g.rollingPoint M x).G = G x :=
    (values (g.pos.trans_le (le_max_left A M)) x (by rw [max_eq_right hl]; exact hx.toInside : Inside (max A M) x)).2.2
  rw [←h₀]
  rfl

end Gauge
end Critical.Shield.Method.Vary
