import PaperAlignment.PowerLensTrialPhysical
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensTrialResultInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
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


open scoped ProbabilityTheory

variable [HeatRatio]
set_option maxHeartbeats 2200000
/-- Uniform in every polynomial initial window, for the calibrated physical law
at any short heat. The point estimate and local approximation are relative to
the current block height. Both triggering events can occur in the same union. -/
theorem T_supp_short_trial_orders {σ₁ : ℝ} (hσ₁ : 0 < σ₁) (uσ₁ : σ₁ ≤ 1/100) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (K₀ : ℝ) (hK : 2 ≤ K₀) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → ∀ (M : ℝ) (F : ℕ),
        ∃ (a : ℕ) (τ : ℝ), 0 < τ ∧ ∀ v o : ℕ,
        ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          Real.exp y ≤ (⌊A⌋₊:ℝ)^F * Tangent.Radii.radius N A θ 0 →
          ∀ (e : s.Shot y) {a₁ b₁ : ℝ}, |a₁| ≤ N →
            |b₁| ≤ (2+C)*(x₀.2.1^2)^2 → ∀ x : TangentV,
          let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
          let H := trialInput x₀.2.1 N x
          ∀ p : PT,
            let V := d.shortRowEntry hσ₁ (Nat.zero_le (Tangent.Radii.count N A θ)) X e.bound e.arc p
            let Q := d.paperMajor X H k
            Bound ν₀ 128 V (A^a*Q) ∧
            (∀ u : ℝ, 0 ≤ u →
              let S := A^a * (Real.exp (-(τ*u))*Q) + Real.exp (-K₀*A)*H
              (u*Real.exp y ≤ dist p.1 p.2 → Bound ν₀ 128 V S) ∧
              Bound ν₀ 128 (fun z => V z - (ν₀)[V | (rawInfo W (testing (u*Real.exp y) p.1)).space] z) S) ∧
            ∀ {ι : Type} (I : Finset ι) (S : ι → Set (ℕ → Ω)), (I.card:ℝ) ≤ A^o →
              (∀ i ∈ I, d.JumpTrigger e (S i) ∨ d.JumpTriggerRatio e (S i)) →
              Bound ν₀ 64 ((⋃ i ∈ I, S i).indicator V) ((A^v)⁻¹*Q) := by

  filter_upwards [T_supp_short_trial_calibrated hσ₁ uσ₁ W φ (K₀+6)
    (by linarith only [hK])] with β hp
  filter_upwards [hp] with B hp
  obtain ⟨q,m,hM,he⟩ := hp
  refine ⟨q,m,hM,?_⟩
  filter_upwards [he] with R he
  filter_upwards [he] with J he
  intro θ hθ M F
  obtain ⟨a,τ,ht',he⟩ := he hθ M F
  refine ⟨a+6,τ,ht',?_⟩
  intro v o
  filter_upwards [he (v+6) o] with N he
  intro A C x₀ s d hreg hx hrun k hk y h₁ h₂ hcut e a₁ b₁ ha hb x X H p V Q
  obtain ⟨hw,hg,hq⟩ := d.earlier_board_strength hx
  have hX := d.trial_budget_origin hw hreg hg hq ha hb x
  have hA := s.pos
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_right hX.nn (pow_pos hA 6)
  obtain ⟨h₃,h₄,h₅⟩ := he d hreg hx hrun hk y h₁ h₂ hcut e X hX p
  have hm := trial_major_reduce (d:=d) hk.le X H
  have he : Real.exp (-(K₀+6)*A)*(A^6*H) ≤ Real.exp (-K₀*A)*H := by
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ s.pos.le (show A ≤ Real.exp A by linarith only [Real.add_one_le_exp A]) 6)
      (Real.exp_pos _).le).trans_eq ?_) hH
    rw [←Real.exp_nat_mul,←Real.exp_add]
    push_cast
    congr 1
    ring
  have hh := mul_le_mul_of_nonneg_left hm (pow_nonneg s.pos.le a)
  rw [←mul_assoc,←pow_add] at hh
  refine ⟨h₃.mono hh,?_,?_⟩
  · intro u hu S
    obtain ⟨h₆,h₇⟩ := h₄ u hu
    have hh := add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm (Real.exp_pos (-(τ*u))).le) (pow_nonneg s.pos.le a)) he
    rw [mul_left_comm (Real.exp (-(τ*u))) (A^6),←mul_assoc (A^a) (A^6),←pow_add] at hh
    exact ⟨fun hd => (h₆ hd).mono hh,h₇.mono hh⟩
  intro ι I S hI hE
  refine (h₅ I S hI hE).mono ?_
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (A^(v+6))⁻¹)).trans_eq ?_
  unfold Q
  rw [pow_add]
  field_simp
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary
end
