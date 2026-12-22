import PaperAlignment.EarlierFocusedSigma
import PaperAlignment.EarlierFocusedSupp
import PaperAlignment.PowerLensMildSupport
import PaperAlignment.PowerLensProjectionJump
import PaperAlignment.EarlierTrialOrigin
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildResultulMildTransformearlierFocusedAllBlocksUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces

open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)

local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot

variable {K₀ : ℝ}

variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))

variable {F c ξ U₀ : ℝ} {d}

variable {V : Input} {γ η Z E K' : ℝ} {e}

variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}


variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} {g₀ : TrueRule q}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}

open scoped ProbabilityTheory
variable {χ D₀ γ₀ ρ v Z₀ : ℝ} {a₁ a₂ : EarlierDrift}
variable {τ T S F₀ : ℝ} {a₀ : PulseInitial q} {g₁ g₂ : ℕ}

variable {σ : ℝ} (hσ : 0 < σ)
theorem mild_enlarge {e : s.Shot y} {a b : ℕ} (hA : 1 ≤ A)
    (hQ : 0 ≤ d.paperMajor X H₁ k) (hab : a ≤ b) (ht : γ ≤ τ)
    (h : d.MildPaper hσ e X k a H₁ K₀ τ ∧ d.MildRare hσ e X k (a+1) H₁) :
    d.MildPaper hσ e X k b H₁ K₀ γ ∧ d.MildRare hσ e X k (b+1) H₁ := by
  have ha := zero_le_one.trans hA
  constructor
  · intro l hl hl' hl₀ p V u hu S
    obtain ⟨h₁,h₂⟩ := h.1 hl hl' hl₀ p u hu
    have hh := add_le_add (mul_le_mul (pow_le_pow_right₀ hA hab)
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_right ht hu))) hQ) (by positivity) (by positivity))
      (le_refl (Real.exp (-(K₀+2)*A)*H₁))
    exact ⟨fun hd => (h₁ hd).mono hh,fun U hU => (h₂ U hU).mono hh⟩
  intro l hl hl' hl₀ p V
  have h₁ := (h.2 hl hl' hl₀ p).1.mono
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (Nat.succ_le_succ hab)) hQ)
  exact ⟨h₁,fun v o {ι} I S hI he => jump_rare_input (zero_lt_one.trans_le hA) hQ h₁ I S hI he⟩

set_option maxHeartbeats 2600000
theorem mild_trial_reduce {e : s.Shot y} (hk : k ≤ endIndex) {a : ℕ} {τ : ℝ}
    (hH : 0 ≤ H₁)
    (h : d.MildPaper hσ e X k a (A^6*H₁) (K₀+6) τ ∧ d.MildRare hσ e X k (a+1) (A^6*H₁)) :
    d.MildPaper hσ e X k (a+6) H₁ K₀ τ ∧ d.MildRare hσ e X k (a+6+1) H₁ := by
  have hA := s.pos
  have hm := trial_major_reduce (d:=d) hk X H₁
  have hQ := (d.charge_nn hk X).trans (d.charge_le_paperMajor hk X hH)
  have he : Real.exp (-(K₀+6+2)*A)*(A^6*H₁) ≤ Real.exp (-(K₀+2)*A)*H₁ := by
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ s.pos.le (show A ≤ Real.exp A by linarith only [Real.add_one_le_exp A]) 6)
      (Real.exp_pos _).le).trans_eq ?_) hH
    rw [←Real.exp_nat_mul,←Real.exp_add]
    push_cast
    congr 1
    ring
  constructor
  · intro l hl hl' hl₀ p V u hu S
    obtain ⟨h₁,h₂⟩ := h.1 hl hl' hl₀ p u hu
    have hh := add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm (Real.exp_pos (-(τ*u))).le) (pow_nonneg s.pos.le a)) he
    rw [mul_left_comm (Real.exp (-(τ*u))) (A^6),←mul_assoc (A^a) (A^6),←pow_add] at hh
    exact ⟨fun hd => (h₁ hd).mono hh,fun U hU => (h₂ U hU).mono hh⟩
  intro l hl hl' hl₀ p V
  have hh := mul_le_mul_of_nonneg_left hm (pow_nonneg s.pos.le (a+1))
  rw [←mul_assoc,←pow_add,show a+1+6=a+6+1 by omega] at hh
  have h₁ := (h.2 hl hl' hl₀ p).1.mono hh
  exact ⟨h₁,fun v o {ι} I S hI he => jump_rare_input hA hQ h₁ I S hI he⟩


end Board
end Gauge
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildResultulMildSuppressionearlierFocusedSuppUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces

open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)

local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot

variable {K₀ : ℝ}

variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))

variable {F c ξ U₀ : ℝ} {d}

variable {V : Input} {γ η Z E K' : ℝ} {e}

variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}


variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} {g₀ : TrueRule q}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}

open scoped ProbabilityTheory
variable {χ D₀ γ₀ ρ v Z₀ : ℝ} {a₁ a₂ : EarlierDrift}

variable {τ : ℝ} {a₀ : ℕ}

variable {σ : ℝ} (hσ : 0 < σ)
def MildSuppression (d : Board s w N θ M) (e : s.Shot y) (X : TangentV) (k v o : ℕ) (H : ℝ) :=
  ∀ {l : ℕ}, k ≤ l → l ≤ k+1 → ∀ (hl : l ≤ endIndex) (p : PT),
    let V := d.shortRowEntry hσ hl X e.bound e.arc p
    ∀ {ι : Type} (I : Finset ι) (S : ι → Set (ℕ → Ω)), (I.card:ℝ) ≤ A^o →
      (∀ i ∈ I, d.JumpTrigger e (S i)) →
      Bound ν₀ 64 ((⋃ i ∈ I, S i).indicator V) ((A^v)⁻¹*d.paperMajor X H k)
variable [HeatRatio]
def MildSuppressionRatio (d : Board s w N θ M) (e : s.Shot y) (X : TangentV) (k v o : ℕ) (H : ℝ) :=
  ∀ {l : ℕ}, k ≤ l → l ≤ k+1 → ∀ (hl : l ≤ endIndex) (p : PT),
    let V := d.shortRowEntry hσ hl X e.bound e.arc p
    ∀ {ι : Type} (I : Finset ι) (S : ι → Set (ℕ → Ω)), (I.card:ℝ) ≤ A^o →
      (∀ i ∈ I, d.JumpTriggerRatio e (S i)) →
      Bound ν₀ 64 ((⋃ i ∈ I, S i).indicator V) ((A^v)⁻¹*d.paperMajor X H k)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildResultpcLensProjectionJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 120000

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

open Shot
open scoped ProbabilityTheory
variable {k a : ℕ} {K₀ τ : ℝ} {e : s.Shot y}

variable {σ : ℝ} (hσ : 0 < σ)
def MildFinite (e : s.Shot y) (X : TangentV) (k a : ℕ) (H K₀ τ : ℝ) :=
  ∀ {l : ℕ}, k ≤ l → l ≤ k+1 → ∀ (hl : l ≤ endIndex) (p : PT),
    let V := d.shortRowEntry hσ hl X e.bound e.arc p
    ∀ u : ℝ, 0 ≤ u →
      let S := A^a*(Real.exp (-(τ*u))*d.paperMajor X H k) + Real.exp (-(K₀+2)*A)*H
      (u*Real.exp y ≤ dist p.1 p.2 → Bound ν₀ 128 V S) ∧
      ∀ U : ℝ, (if l = k then u else u+motionWindow M N θ)*Real.exp y ≤ U →
        Bound ν₀ 128 (fun z => V z - (ν₀)[V | sourceInfo W (s.grid.firstFace y) p.1 U] z) S

theorem projection_mild_rows (hk : k < endIndex) (hr : Regime C N θ)
    (hy : rad k ≤ Real.exp y) (h : d.MildPaper hσ e X k a H K₀ τ) :
    d.MildFinite hσ e X k a H K₀ τ := by
  intro l hl hu hl₀ p V u hu₀ S
  obtain ⟨hf,hh⟩ := h hl hu hl₀ p u hu₀
  refine ⟨hf,?_⟩
  intro U hU
  have hx : Integrable V ν₀ :=
    ((h hl hu hl₀ p 0 le_rfl).1 (by rw [zero_mul]; exact dist_nonneg)).integral (by decide)
  exact projection_bound (d.projection_short hσ hk hl₀ hu X hr e hy p U hx) (hh U hU)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
