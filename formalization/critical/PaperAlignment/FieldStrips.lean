import PaperAlignment.FieldSites
import PaperAlignment.SpeedAnchor
import PaperAlignment.FieldPrepare

/-! Explicit simultaneous statement. A fixed positive lower bound for g
at each scale is automatic by Site.paper. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fieldResultFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open RealAxis (Controlled)

open Trajectory.Chart (fieldCost)
open scoped ENNReal

def CalibratedOn (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N η : ℝ) (n : ℕ)
    (r : Rules) (v : PaperField r N n η)
    (F : ∀ {A}, Gauge W φ m B A → Input → ℝ)
    (D : ∀ {A}, Gauge W φ m B A → Input → State → ℝ) : Prop :=
  ∀ {a b L A : ℝ} (s : Gauge W φ m B A), ⌊A⌋₊ = n → N ≤ A →
    ∀ γ : ℝ → StripPoint, (∀ t ∈ Icc a b, HasDerivAt γ (direction (v.velocity (γ t))) t) →
    (∀ t ∈ Icc a b, interiorSite W φ m B J R N L A η n (γ t)) →
    ∀ G : ℝ → ℝ, (∀ t ∈ Icc a b, HasDerivAt G
      (-D s (fromPaper (γ t)) (reversePhys (γ t) (v.velocity (γ t)))) t) →
    eVariationOn (fun t => F s (fromPaper (γ t))-G t) (Icc a b) ≤
      ENNReal.ofReal (fieldCost r.K N r.c * (b-a))

theorem DiagonalTest.calibrated {F : ∀ {A}, Gauge W φ m B A → Input → ℝ}
    {D : ∀ {A}, Gauge W φ m B A → Input → State → ℝ}
    (h : DiagonalTest W φ m B J R N r F D) (v : PaperField r N n η) :
    CalibratedOn W φ m B J R N η n r v F D :=
  by
    intro a b L A s he ha γ hγ hs G hg
    exact DiagonalTest.paper h v s he ha hγ hs hg

structure StripEstimates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R α C θ K Z N : ℝ)
    (n : ℕ) (r : Rules) (v : PaperField r N n (1/Real.sqrt (2*N))) : Prop where
  speeds : ∀ L p, PaperSite W φ m B J R N L (1/Real.sqrt (2*N)) n p →
    let q := p.2.1.2.1
    let s₀ := Tangent.Radii.radius N (max N (n:ℝ)) θ 0
    |(v.velocity p).2.1 + Gauge.leading p.2.2*q^2| ≤
      (Tangent.cost C+37)*q^2*N^(-1/200:ℝ) ∧
    ‖kinetic (v.velocity p)‖ ≤ (184*(1+C)+1)*q*N^(-1/200:ℝ) ∧
    s₀^2 * |(v.velocity p).1| ≤ 2*N
  mean : ∀ {A} (s : Gauge W φ m B A), ⌊A⌋₊ = n → N ≤ A → ∀ L,
    v.Controls (fun p => PaperSite W φ m B J R N L (1/Real.sqrt (2*N)) n p ∧ A ≤ p.1)
      (s.view (-β*L)) (cost r N)
  laws : ∀ L, (4/3)*N ≤ L → L ≤ 2*N →
    ∃ F : (Fourier → ℝ) → StripPoint → ℝ,
      (∀ w, Site W φ m B J R N L n w → ∃ h : RealAxis.Anchor φ (Seed.copy W 0),
        h.law = stateLaw W φ (-w.1) w.2.1 ∧ h.sized Z K α ∧
          ∀ f, Controlled Z f → h.average f = F f w) ∧
      ∀ f, Controlled Z f → v.Controls
        (PaperSite W φ m B J R N L (1/Real.sqrt (2*N)) n) (F f) (K * Real.exp (-5*α*Z))
  clock : CalibratedOn W φ m B J R N (1/Real.sqrt (2*N)) n r v
    (fun {_} g => g.movingClock N) (fun {_} g => g.clockShift N)
  matrix : ∀ i j : Fin 4, i ≤ j → CalibratedOn W φ m B J R N (1/Real.sqrt (2*N)) n r v
    (fun {_} g => g.movingEntry N i j) (fun {_} g w a => g.matrixShift N w a i j)

def FieldsOnStrips (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B α : ℝ) : Prop :=
  ∃ᶠ R in atTop, ∃ᶠ J in atTop, ∃ (r : Rules) (C θ K : ℝ),
    0 < θ ∧ θ ≤ 1/5000 ∧ r.δ ≤ 1/400 ∧ 0 ≤ K ∧
    ∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z),
      ∀ n : ℕ, activeStrip N n → N < (n:ℝ)+1 →
      ∃ v : PaperField r N n (1/Real.sqrt (2*N)), StripEstimates W φ m B J R α C θ K Z N n r v

theorem fieldsOnStrips (h : Trajectory.Chart.JointFields φ W m B α) (hb : β ≤ 1) :
    FieldsOnStrips W φ m B α := by
  refine h.mono fun R hR => hR.mono ?_
  rintro J ⟨r,C,θ,hθ,hθ',hδ,⟨K,hK,hlaw⟩,hN⟩
  refine ⟨r,C,θ,K,hθ,hθ',hδ,hK,?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp hN
  filter_upwards [hlaw,eventually_ge_atTop M,eventually_ge_atTop (64:ℝ)] with Z hz hm h₆₄
  intro N hn n ha ht
  have hn' := h₆₄.trans hn.1
  have hp : 0 < N := by linarith
  obtain ⟨_,hg,hd,hs,hv⟩ := hM N (hm.trans hn.1)
  obtain ⟨v⟩ := hv n ha (1/Real.sqrt (2*N)) (by positivity)
  exact ⟨v,fun _ _ h => hs.anchor v ht h (hg.covers _ h.1.range) hb hn',
    fun s he hA => hg.paper v s he hA,fun _ hl hu => (hz N hn).paper hK v hl hu ha ht,
    DiagonalTest.calibrated hd.scalar v,fun i j hij => DiagonalTest.calibrated (hd.entries i j hij) v⟩

end Critical.Shield.Method.Vary
