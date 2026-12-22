import PaperAlignment.FieldCorrection
import PaperAlignment.FieldMean

/-! A single field for all entries of the matrix and the clock.
The calibration term is evaluated on the reverse (log ε) velocity. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fieldCorrectedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {a b : ℝ} {γ : ℝ → StripPoint}

def reversePhys (p : StripPoint) (v : State) : State :=
  (-v.1, -v.2.1 / (2*Real.sqrt p.2.1.2.1), -v.2.2)

theorem reversePhys_eq {p : StripPoint} (hp : 0 < p.2.1.2.1) (v : State) :
    reversePhys p (physicalSpeed (Real.sqrt p.2.1.2.1) v) = v := by
  have hs := Real.sqrt_pos.mpr hp
  simp only [reversePhys,physicalSpeed,neg_neg]
  congr 2
  field_simp

def interiorSite (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N L A η : ℝ)
    (n : ℕ) (p : StripPoint) : Prop :=
  PaperSite W φ m B J R N L η n p ∧ A < p.1 ∧ p.1 < (n:ℝ)+1

theorem DiagonalTest.paper
    {f : ∀ {A}, Gauge W φ m B A → Input → ℝ}
    {d : ∀ {A}, Gauge W φ m B A → Input → State → ℝ}
    (h : DiagonalTest W φ m B J R N r f d)
    (v : PaperField r N n η) (s : Gauge W φ m B A)
    (he : ⌊A⌋₊ = n) (ha : N ≤ A)
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (direction (v.velocity (γ t))) t)
    (hs : ∀ t ∈ Icc a b, interiorSite W φ m B J R N L A η n (γ t))
    {G : ℝ → ℝ}
    (hg : ∀ t ∈ Icc a b, HasDerivAt G
      (-d s (fromPaper (γ t)) (reversePhys (γ t) (v.velocity (γ t)))) t) :
    eVariationOn (fun t => f s (fromPaper (γ t)) - G t) (Icc a b) ≤
      ENNReal.ofReal (fieldCost r.K N r.c * (b-a)) := by
  have hk : 0 < r.K := lt_of_lt_of_le (by norm_num) r.size
  apply reverse_variation _ (by unfold fieldCost; positivity)
  apply corrected_slow (γ:=fun t => fromPaper (γ (-t))) (F:=f s) (G:=fun t => G (-t))
  intro t ht
  have hu : -t ∈ Icc a b := by constructor <;> linarith only [ht.1,ht.2]
  obtain ⟨⟨hs₀,he₀,hp⟩,h₁,h₂⟩ := hs _ hu
  have ha' : A < -(fromPaper (γ (-t))).1 := by simpa [fromPaper] using h₁
  obtain ⟨hd,hl,hr⟩ := (h s he ha ha'.le hs₀).2 ha' (by simpa [fromPaper] using h₂)
  obtain ⟨x,hx,hv,hk'⟩ := v.match_direction hd he₀ hp
  refine ⟨hl,x,d s (fromPaper (γ (-t))) x,?_,?_,hr x hx hk'⟩
  · have hh := v.formula hp hv (hγ _ hu) rfl
    have hu' := hh.scomp t ((hasDerivAt_id' t).neg)
    simpa [Function.comp_def,smul_eq_mul] using hu'
  have hg' := hg _ hu
  rw [hv,reversePhys_eq hp] at hg'
  simpa [Function.comp_def] using hg'.comp t ((hasDerivAt_id' t).neg)

end Critical.Shield.Method.Vary
