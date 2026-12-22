import Critical.TransitTrialGreenOpen

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance trialGreenClosedActualFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room


variable (h : s.Room w)
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}



private theorem equal_decisions {u : Input} (g : s.Room u) (ht : u.2.1.2.2 = w.2.1.2.2)
    (hj : j ≤ s.grid.k) (ha : t ∈ s.grid.arc j) :
    (g.contact hj ha).a = (h.contact hj ha).a := by
  have hh : g.data.G = h.data.G := by
    rw [data,data,(values _ _ g.inside).2.2,(values _ _ h.inside).2.2]
    unfold Trajectory.Body.G
    rw [ht]
  change matrixHeat g.data.G g.cube = matrixHeat h.data.G h.cube
  have equal {Q R : KineticMatrix} (hQ : matrixCube Q (1/8)) (hR : matrixCube R (1/8))
      (h : Q = R) : matrixHeat Q hQ = matrixHeat R hR := by subst R; rfl
  exact equal _ _ hh

private theorem column_bound {c : Contact (ℕ → Ω) β}
    {d : ℕ → Contact (ℕ → Ω) β} {r τ D U : ℝ} (hu : 0 ≤ U)
    (hs : ∀ i, (d i).s = c.s) (ha : ∀ i, (d i).a = c.a)
    (hg : ∀ᵐ z ∂ν₀, Tendsto (fun i => (d i).G z) atTop (𝓝 (c.G z)))
    (E : ℕ → Set (ℕ → Ω)) (hp : ∀ i, (ν₀).real (E i) ≤ U)
    (hcol : ∀ i z, z ∉ E i → ColumnTest (d i) z τ r D) :
    ∃ G, MeasurableSet G ∧ (ν₀).real G ≤ U ∧ ∀ z ∉ G, ColumnTest c z τ r D := by
  refine trial_measurize (ν₀) (fun z => ColumnTest c z τ r D) ?_
  refine Spatial.Gate.bounded_limit (V:=E) hu ?_ hp
  filter_upwards [hg] with z hz hn
  filter_upwards [column_open (z:=z) (r:=r) (τ:=τ) (D:=D) hs ha hz hn] with i hi
  exact Classical.byContradiction fun hh => hi (hcol i z hh)

private theorem contact_clock (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j) :
    (h.contact hj ht).s = -t := rfl

private theorem limit_of_columns {Y D U : ℝ} (a : s.Account Y) (hj : j ≤ s.grid.k)
    (ht : t ∈ s.grid.arc j) (hu : 0 ≤ U) {b : ℕ → Input} (hb : Tendsto b atTop (𝓝 w))
    (g : ∀ i, s.Room (b i)) (he : ∀ i, (b i).2.1.2.2 = w.2.1.2.2)
    (E : ℕ → Set (ℕ → Ω)) (hp : ∀ i, (ν₀).real (E i) ≤ U)
    (hcol : ∀ i z, z ∉ E i → ColumnTest ((g i).contact hj ht) z s.startTime (Real.exp t) D) :
    ∃ G, MeasurableSet G ∧ (ν₀).real G ≤ U ∧ ∀ z ∉ G,
      ColumnTest (h.contact hj ht) z s.startTime (Real.exp t) D := by
  refine column_bound (P:=P) (c:=h.contact hj ht) (d:=fun i => (g i).contact hj ht)
    (r:=Real.exp t) (τ:=s.startTime) (D:=D) hu
    (fun i => ((g i).contact_clock hj ht).trans (h.contact_clock hj ht).symm)
    (fun i => h.equal_decisions (g i) (he i) hj ht) ?_ E hp hcol
  filter_upwards [h.sample_move (Y:=Y) g hb] with z hz
  exact h.moving_arc_green a g hj ht hz

theorem column_limit {Y D U : ℝ} (a : s.Account Y) (hj : j ≤ s.grid.k)
    (ht : t ∈ s.grid.arc j) (hu : 0 ≤ U)
    (hf : ∃ᶠ u in 𝓝 w, ∃ g : s.Room u, u.2.1.2.2 = w.2.1.2.2 ∧
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ U ∧
        ∀ z ∉ E, ColumnTest (g.contact hj ht) z s.startTime (Real.exp t) D) :
    ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ U ∧
      ∀ z ∉ E, ColumnTest (h.contact hj ht) z s.startTime (Real.exp t) D := by
  obtain ⟨b,hb,hg⟩ := exists_seq_forall_of_frequently hf
  choose g he E _hm hp hcol using hg
  exact h.limit_of_columns a hj ht hu hb g he E hp hcol

end Room
end Gauge
end Critical.Shield.Method.Vary
