import PaperAlignment.DampedBoard
import PaperAlignment.DecayObservations
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance scalarPointTestFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

variable [StandardBorelSpace Ω] [Nonempty Ω] {f : ℕ} {len : ℕ → ℕ} {δ c α : ℝ}



open Trajectory (physicalRay physicalSpeed StripPoint)
open RealAxis (Controlled)

open TwoLoop.Physical
open Trajectory.Chart (fieldCost)

def DampedPointTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C θ M Z K α E : ℝ)
    (r : Rules) : Prop :=
  ∀ n : ℕ, activeStrip N n → N < (n:ℝ)+1 →
    ∀ w : Input, (∃ L, Site W φ m B J R N L n w) →
    let A := max N (n:ℝ)
    ∃ (s : Gauge W φ m B A) (d : Gauge.Board s w N θ M) (v : State),
      let T := s.measurements d.fit d.small d.room (d.price d.cumulant d.fourth)
      Shooting.Decays N A θ C w.2.1.2.1 (Gauge.leading w.2.1) T v ∧ d.ScalarTests v E ∧
      (∀ {L₁ A₁ : ℝ} (s₁ : Gauge W φ m B A₁), ⌊A₁⌋₊ = n → N ≤ A₁ → A₁ ≤ -w.1 →
        Site W φ m B J R N L₁ n w → AffineTest (s₁.view (-β*L₁)) w v (cost r N)) ∧
      (∀ {L₁ A₁ : ℝ} (s₁ : Gauge W φ m B A₁), ⌊A₁⌋₊ = n → N ≤ A₁ → A₁ < -w.1 →
        -w.1 < (n:ℝ)+1 → Site W φ m B J R N L₁ n w →
        ∀ x₀ : State, ‖kinetic x₀‖ ≤ 1/16 →
        (∀ i j, |G w.2.1 i j - G x₀ i j| ≤ β/1024) →
        matrixCube (s₁.frozenMatrix N w x₀) (1/64) → 1/(8*N) ≤ s₁.frozenVar N w x₀ →
        AffineTest (fun u => s₁.frozenClock N u x₀) w v (fieldCost 1280 N (1/24000)) ∧
        ∀ i j, AffineTest (fun u => s₁.frozenMatrix N u x₀ i j) w v (fieldCost 1280 N (1/24000))) ∧
      ∀ L ∈ Icc ((4/3)*N) (2*N), Site W φ m B J R N L n w →
        ∃ (F : (Fourier → ℝ) → Input → ℝ),
          (∀ u, Site W φ m B J R N L n u → ∃ h : RealAxis.Anchor φ (Seed.copy W 0),
            h.law = stateLaw W φ (-u.1) u.2.1 ∧ h.sized Z K α ∧
              ∀ f, Controlled Z f → h.average f = F f u) ∧
          ∀ f, Controlled Z f → AffineTest (F f) w v (K * Real.exp (-5*α*Z))

theorem DecayOnStrip.damped_points {Z E : ℝ} (hN : 0 < N)
    (htest : ∀ {n : ℕ} {A M θ : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Gauge.Board s w N θ M),
       ActiveCenter W φ m B J R N n w → ⌊A⌋₊ = n → A = max N (n:ℝ) →
       let T := s.measurements d.fit d.small d.room (d.price d.cumulant d.fourth)
       ∀ v, Shooting.Decays N A θ C w.2.1.2.1 (Gauge.leading w.2.1) T v → d.ScalarTests v E)
    (h : DecayOnStrip W φ m B J R N C θ M r) (ho : ObservesMean W φ m B J R N r)
    (hl : LawRays W φ m B J R N Z K α r)
    (href : Gauge.PatchTests W φ m B J R N r) :
    DampedPointTests W φ m B J R N C θ M Z K α E r := by
  rintro n hn ht w ⟨L,hs⟩ A
  have ha : ActiveCenter W φ m B J R N n w := by
    refine ⟨ht,?_⟩
    intro he
    exact (he.self_of_nhdsWithin hs.range) ⟨L,hs⟩
  obtain ⟨s,d,v,hd,hv,_⟩ := h n hn w hs.range ha
  have hv₀ := hv.self_of_nhdsWithin hs.range
  have hg : 0 < w.2.1.2.1 := by
    obtain ⟨_,_,h⟩ := hs.gauge
    exact pos_of_mul_pos_left (Real.pi_pos.trans_le h.valid.strength.1) (Real.sqrt_nonneg _)
  have he := (ha.2.floor_eq hN).resolve_right (ne_of_lt ht)
  refine ⟨s,d,v,hd,htest d ha he rfl v hd,?_,?_,?_⟩
  · intro L₁ A₁ s₁ he hu ha₁ hh
    refine Trajectory.physical_pointtest hg (ho.regular s₁ he hu w ha₁ hh) ?_
    obtain ⟨_,hi⟩ := ho.instruments n
    rw [hi] at hv₀
    exact (views_good.mp hv₀).2 s₁ he hu ha₁ hh
  · intro L₁ A₁ s₁ he hu ha₁ ht₁ hh x₀ hk hc hG hb
    have H := href.kinetic (x₀:=x₀) s₁ he hu ha₁ ht₁ hh v hv₀ hk hc hG hb
    exact ⟨AffineTest.of_local hg H.1,
      fun i j => AffineTest.of_local hg (H.2 i j)⟩
  intro L hL hsite
  obtain ⟨F,hF⟩ := hl L hL.1 hL.2 n hn ht
  refine ⟨F,fun u hu => (hF u hu).2.1,?_⟩
  intro f hf
  obtain ⟨hl,hr⟩ := (hF w hsite).2.2 f hf
  exact Trajectory.physical_pointtest hg hl (hr v hv₀)

end Critical.Shield.Method.Vary
