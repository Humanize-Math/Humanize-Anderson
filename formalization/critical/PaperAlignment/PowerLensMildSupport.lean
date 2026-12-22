import PaperAlignment.PowerLensMildRate
import PaperAlignment.EarlierFocusedSupport
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildRangeearlierFocusedJoinedUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} 
variable {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) {g₀ : BriefFullRule q hσ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}

open scoped ProbabilityTheory
variable {χ D₀ γ₀ ρ v Z₀ : ℝ} {a₁ a₂ : EarlierDrift}

variable {T τ : ℝ}

def MildRange (d : Board s w N θ M) (e : s.Shot y) (X : TangentV) (k : ℕ)
    (H K₀ τ R : ℝ) :=
  ∀ {l : ℕ}, k ≤ l → l ≤ k+1 → ∀ (hl : l ≤ endIndex) (p : PT),
    let V := d.shortRowEntry hσ hl X e.bound e.arc p
    ∀ u : ℝ, 0 ≤ u →
      let S := R*(Real.exp (-(τ*u))*d.paperMajor X H k) + Real.exp (-(K₀+2)*A)*H
      (u*Real.exp y ≤ dist p.1 p.2 → Bound ν₀ 128 V S) ∧
      ∀ U : ℝ, u*Real.exp y ≤ U →
        (motionBoundary φ m ≤ u → ∀ j < l, u/2*Real.exp y + motionWindow M N θ * rad j ≤ U) →
          Bound ν₀ 128 (fun z => V z - (ν₀)[V | (rawInfo W (testing U p.1)).space] z) S

end Board
end Gauge
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildSupportearlierFocusedSupportUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} 
variable {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) {g₀ : BriefFullRule q hσ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}

open scoped ProbabilityTheory
variable {χ D₀ γ₀ ρ v Z₀ : ℝ} {a₁ a₂ : EarlierDrift}

variable {τ : ℝ} {a₀ : ℕ}

def MildRare (d : Board s w N θ M) (e : s.Shot y) (X : TangentV) (k a : ℕ) (H : ℝ) :=
  ∀ {l : ℕ}, k ≤ l → l ≤ k+1 → ∀ (hl : l ≤ endIndex) (p : PT),
    let V := d.shortRowEntry hσ hl X e.bound e.arc p
    Bound ν₀ 128 V (A^a*d.paperMajor X H k) ∧
    ∀ v o : ℕ, ∀ {ι : Type} (I : Finset ι) (S : ι → Set (ℕ → Ω)), (I.card:ℝ) ≤ A^o →
      (∀ i ∈ I, MeasurableSet (S i) ∧ (ν₀).real (S i) ≤ ((A^(a+v+o))⁻¹)^128) →
      Bound ν₀ 64 ((⋃ i ∈ I, S i).indicator V) ((A^v)⁻¹*d.paperMajor X H k)

theorem mild_range_rare {e : s.Shot y} (hA : 2 ≤ A) (hK : 2 ≤ K₀) (hH : 0 ≤ H₁)
    (hQ : Real.exp (-A)*H₁ ≤ d.paperMajor X H₁ k)
    (h : d.MildRange hσ e X k H₁ K₀ τ (A^a₀)) :
    d.MildRare hσ e X k (a₀+1) H₁ := by
  intro l hl hl' hl₀ p V
  have h₀' := (mul_nonneg (Real.exp_pos _).le hH).trans hQ
  have he : Real.exp (-(K₀+2)*A)*H₁ ≤ d.paperMajor X H₁ k :=
    le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_right hK s.pos.le,s.pos])) hH) hQ
  have hp := (h hl hl' hl₀ p 0 le_rfl).1 (by rw [zero_mul];exact dist_nonneg)
  rw [mul_zero,neg_zero,Real.exp_zero,one_mul] at hp
  have h₁ : 1 ≤ A^a₀ := one_le_pow₀ (by linarith only [hA] : 1 ≤ A)
  have h₂ : d.paperMajor X H₁ k ≤ A^a₀*d.paperMajor X H₁ k := le_mul_of_one_le_left h₀' h₁
  have h₃ : Bound ν₀ 128 V (A^(a₀+1)*d.paperMajor X H₁ k) := by
    refine hp.mono ((add_le_add le_rfl (he.trans h₂)).trans ?_)
    rw [←two_mul,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_right hA (h₀'.trans h₂)
  exact ⟨h₃,fun v o {ι} I S hI he => jump_rare_input s.pos h₀' h₃ I S hI he⟩

theorem mild_range_grow {e : s.Shot y} {T T' : ℝ}
    (hQ : 0 ≤ d.paperMajor X H₁ k) (h : d.MildRange hσ e X k H₁ K₀ τ T)
    (hh : T ≤ T') : d.MildRange hσ e X k H₁ K₀ τ T' := by
  intro l hl hl' hl₀ p V u hu S
  have he := h hl hl' hl₀ p u hu
  have hx := add_le_add (mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ Real.exp (-(τ*u))*d.paperMajor X H₁ k))
    (le_refl (Real.exp (-(K₀+2)*A)*H₁))
  exact ⟨fun hd => (he.1 hd).mono hx,fun U hU hW => (he.2 U hU hW).mono hx⟩
def MildPaper (d : Board s w N θ M) (e : s.Shot y) (X : TangentV) (k a : ℕ) (H K₀ τ : ℝ) :=
  ∀ {l : ℕ}, k ≤ l → l ≤ k+1 → ∀ (hl : l ≤ endIndex) (p : PT),
    let V := d.shortRowEntry hσ hl X e.bound e.arc p
    ∀ u : ℝ, 0 ≤ u →
      let S := A^a*(Real.exp (-(τ*u))*d.paperMajor X H k) + Real.exp (-(K₀+2)*A)*H
      (u*Real.exp y ≤ dist p.1 p.2 → Bound ν₀ 128 V S) ∧
      ∀ U : ℝ, (if l = k then u else u+motionWindow M N θ)*Real.exp y ≤ U →
        Bound ν₀ 128 (fun z => V z - (ν₀)[V | (rawInfo W (testing U p.1)).space] z) S

theorem mild_range_geometry {e : s.Shot y} (hk : k ≤ endIndex) (hr : Regime C N θ)
    (hs : rad k ≤ Real.exp y) (hw : 4*(16*|M|+2) ≤ N^(θ/2))
    (h : d.MildRange hσ e X k H₁ K₀ τ (A^a₀)) :
    d.MildPaper hσ e X k a₀ H₁ K₀ τ := by
  intro l hl hl' hl₀ p V u hu S
  obtain ⟨h₁,h₂⟩ := h hl hl' hl₀ p u hu
  refine ⟨h₁,?_⟩
  intro U hU
  by_cases hx : l = k
  · rw [if_pos hx] at hU
    refine h₂ U hU ?_
    intro h₀' j hj
    have hu₂ : 2 ≤ u := le_trans (by norm_num : (2:ℝ) ≤ 4) ((le_max_left _ _).trans h₀')
    have hjk : j < k := hj.trans_eq hx
    have hs' := (d.fit.site_le hr hjk hk).trans hs
    exact (d.earlier_window_next (hjk.trans_le hk) hw hs' hu₂).trans hU
  rw [if_neg hx] at hU
  refine h₂ U ((d.earlier_window_inside hs hu).1.trans hU) ?_
  intro _ j hj
  have hs' := (d.fit.site_le hr (by omega : j ≤ k) hk).trans hs
  exact (d.earlier_window_inside hs' hu).2.trans hU
end Board
end Gauge
end Critical.Shield.Method.Vary
end
