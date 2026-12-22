import PaperAlignment.ReferencePower

/-! The reference is common along a trajectory. Only its kinetic coordinates enter. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance referenceRangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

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
variable {n : ℕ} {C α Z η : ℝ} {r : Rules}


open Trajectory (StripPoint fromPaper)
open Trajectory.Rules (PaperField)
open Trajectory (physicalSpeed NearLip)
open Trajectory.Chart (fieldCost moveCost)
open scoped ENNReal


open TwoLoop.Physical
variable {x₀ : State}


variable {ε θ E : ℝ} {v : PaperField r N n η}

def PowerSite (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N L A η ε : ℝ)
    (n : ℕ) (x₀ : State) (p : StripPoint) : Prop :=
  interiorSite W φ m B J R N L A η n p ∧
    ∀ i j, |G (fromPaper p).2.1 i j - G x₀ i j| ≤ 2*(n:ℝ)^(-ε)

theorem PowerWindow.site (hw : PowerWindow W φ m B J R N ε)
    (s : Gauge W φ m B A) (he : ⌊A⌋₊ = n) (ha : N ≤ A)
    {p : StripPoint} (hp : PowerSite W φ m B J R N L A η ε n x₀ p) :
    ReferenceSite s N J R L η n x₀ p := by
  obtain ⟨hi,hp⟩ := hp
  exact ⟨hi,hw s he ha (by simpa [fromPaper] using hi.2.1.le)
    (by simpa [fromPaper] using hi.2.2) hi.1.1 x₀ hp⟩

def PowerTrack (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N η ε : ℝ) (n : ℕ)
    (r : Rules) (v : PaperField r N n η) : Prop :=
  ∀ {A} (s : Gauge W φ m B A), ⌊A⌋₊ = n → N ≤ A → ∀ L x₀,
    let S := PowerSite W φ m B J R N L A η ε n x₀
    v.Controls S (fun u => s.frozenClock N u x₀) (fieldCost 1280 N (1/24000)) ∧
    ∀ i j, v.Controls S (fun u => s.frozenMatrix N u x₀ i j) (fieldCost 1280 N (1/24000))

theorem ReferenceTrack.power (h : ReferenceTrack W φ m B J R N η n r v)
    (hw : PowerWindow W φ m B J R N ε) : PowerTrack W φ m B J R N η ε n r v := by
  intro A s he ha L x₀ S
  obtain ⟨hc,hm⟩ := h s he ha L x₀
  have hp (p) (hs : S p) := hw.site s he ha hs
  exact ⟨⟨fun p hs => hc.1 p (hp p hs),
    fun γ hγ => hc.2 γ (fun t ht => hp _ (hγ t ht))⟩,
    fun i j => ⟨fun p hs => (hm i j).1 p (hp p hs),
    fun γ hγ => (hm i j).2 γ (fun t ht => hp _ (hγ t ht))⟩⟩

open RealAxis (Controlled)
variable [StandardBorelSpace Ω] [Nonempty Ω]

def PowerPointTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C θ M Z K α E ε : ℝ)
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
        ∀ x₀ : State, (∀ i j, |G w.2.1 i j - G x₀ i j| ≤ 2*(n:ℝ)^(-ε)) →
        AffineTest (fun u => s₁.frozenClock N u x₀) w v (fieldCost 1280 N (1/24000)) ∧
        ∀ i j, AffineTest (fun u => s₁.frozenMatrix N u x₀ i j) w v (fieldCost 1280 N (1/24000))) ∧
      ∀ L ∈ Icc ((4/3)*N) (2*N), Site W φ m B J R N L n w →
        ∃ (F : (Fourier → ℝ) → Input → ℝ),
          (∀ u, Site W φ m B J R N L n u → ∃ h : RealAxis.Anchor φ (Seed.copy W 0),
            h.law = stateLaw W φ (-u.1) u.2.1 ∧ h.sized Z K α ∧
              ∀ f, Controlled Z f → h.average f = F f u) ∧
          ∀ f, Controlled Z f → AffineTest (F f) w v (K * Real.exp (-5*α*Z))

theorem DampedPointTests.power (h : DampedPointTests W φ m B J R N C θ M Z K α E r)
    (hw : PowerWindow W φ m B J R N ε) : PowerPointTests W φ m B J R N C θ M Z K α E ε r := by
  intro n hn ht w hs A
  obtain ⟨s,d,v,hd,hq,hm,hf,hl⟩ := h n hn ht w hs
  refine ⟨s,d,v,hd,hq,hm,?_,hl⟩
  intro L A₁ g he ha hi hu hx x₀ h₀
  obtain ⟨hk,hc,hG,hv⟩ := hw g he ha hi.le hu hx x₀ h₀
  exact hf g he ha hi hu hx x₀ hk hc hG hv

end Critical.Shield.Method.Vary
