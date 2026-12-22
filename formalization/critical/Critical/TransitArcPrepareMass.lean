import Critical.TransitArcColumnLaw

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMassPreparationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open TwoLoop.Return LinearFlow


open Reset
variable {η C D E : ℝ} {x : State}
local notation "c₀" => Contact (Space Ω) β

open Alarm.Mass.Force
variable {U γ : ℝ}





open Shot
variable [StandardBorelSpace Ω] [Nonempty Ω]

structure PreparedMass (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (s : Gauge W φ m B M) (x : State) (y η D c : ℝ) (a : c₀) : Prop where
  solves : Solution (s.sample x) (s.grid.firstFace y) y a
  paid : Paid W (s.sample x) ⌊(s.sample x).i.length⌋₊ (s.grid.firstFace y)
  near : Screen.Near a.a β
  moment : SwitchMoment P a (s.sample x).τ y M η (400/β) D
  column : ColumnRange P a y (columnCeiling β) (columnError β M y) c

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem mass_plane_at {i : ℕ} {a : Course (Space Ω) m}
    {b : c₀} (hs : Solution a i y b) (k : Grid 4) :
    modeResponse b (torusOperatorMode 1 k) (Meter.refSum (RealAxis.HeatSymbol.time (-y)) 0 k) =
      Shield.Spatial.fixedPlane k b := by
  have he : RealAxis.HeatSymbol.time (-y) = b.S := by rw [← hs.time,neg_neg]; rfl
  rw [he]
  rfl

theorem prepare_mass (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hj : 0 < J)
    (hr : 40 ≤ R) (hu : 12*R ≤ U) (h : Shield.Spatial.ScarceAt W φ m 2 B J U)
    (hv : ∀ᶠ M in atTop, Reset.Available W φ m B J U M) :
    ∀ᶠ M in atTop, ∀ {s : Gauge W φ m B M} {x : State} {y L η : ℝ},
      Trajectory.Body.Safe β J M x → s.Shot y → -M/100 ≤ y → y ≤ -3 → M ≤ L →
      β ≤ η → Through (s.sample x) P y R →
        ∃ a c, PreparedMass W s x y η (L^108) c a := by
  have hp : 0 < R := by linarith only [hr]
  have hu' : 6*R ≤ U := by linarith only [hr,hu]
  filter_upwards [column_safe hg hj,hv,all_probes h hv]
    with M hf hv' hg' s x y L η hx p hy ht hl hη hh
  have hf' := p.sample_face x
  obtain ⟨a,hs⟩ := actual_on s hx hf'
  obtain ⟨hn,h₁,c,hc⟩ := hf hx p hy ht hl a hs
  have hm := hv'.reliable s hx
  have hb := paid_record (s.valid hx) hf'.bound (hm.2 _ hf'.bound (hh.near hp hu' hf').1)
  refine ⟨a,c,hs,hb,hn,⟨h₁,?_⟩,hc⟩
  intro k hk
  rw [mass_plane_at hs]
  refine probe_column (hg' k hk) s hx hk hη hf' ?_ hs
  intro i hi t ht ht'
  exact (hh i (hi.trans hf'.bound) t ht ht').trans_lt
    (mul_lt_mul_of_pos_right (by linarith only [hu,hr]) (s.sample x).i.variance_pos)

end Gauge
end Critical.Shield.Method.Vary
