import PaperAlignment.PowerLensContactPaid
import PaperAlignment.PowerLensContactLocal

/-! Exact transport-order suppression of the complete earlier piece, tested on
    either event family, before accounting for the subsequent motions. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensContactResult : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
attribute [local fun_prop] continuous_physicalHeatVector
variable {i : ℕ} {S : Set (ℕ → Ω)}


open Shot.Backheat Room Shot.Thermal Alarm.OffBall Alarm.Selection
variable {r κ D : ℝ} {a v o : ℕ}


section
variable [HeatRatio]
variable {Z : ℝ} {f : ℕ}


variable {G : ℝ} {D₀ D₁ : Set (ℕ → Ω)} {n : ℕ} {uσ : σ ≤ 1/100} {g : BriefRule q hσ}
  {b : EarlierDrift} {E₀ E₁ E₂ Y₀ Y₁ : (ℕ → Ω) → ℝ}
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "n₀" => (⌊A⌋₊:ℝ)

def EarlierPaid (d : Board s w N θ M) (X : TangentV) (H : ℝ)
    (hk : k < endIndex) (e : s.Shot y) (Z C : ℝ) (n v o : ℕ) (D₀ D₁ : Set (ℕ → Ω)) :=
  ∀ (p : PT) {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)),
    (I.card:ℝ) ≤ A^o → (∀ l ∈ I, d.ScaleGate y (T l)) →
    ∃ B₀ : (ℕ → Ω) → ℝ,
      Bound ν₀ 128 B₀ (C*((A^v)⁻¹*d.mildFullMajor hσ X H k)) ∧
      ∀ᵐ z ∂ν₀, z ∈ d.good → z ∉ D₀ → z ∉ D₁ → z ∈ (⋃ l ∈ I, T l) →
        ∃ j : Fin (2*(2*n)+1),
          let i := candidate θ (chosenPower Z) k j
          let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) j.val).trans hk.le
          let f := largePower θ (chosenPower Z) (2*n)
          Real.exp y/(n₀)^f ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
          ‖d.shortPointOld e hσ hi X z p - d.shortJumpEdge e hσ hi X z p‖ ≤ B₀ z

end

theorem T_supp_earlier_part (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {H : ℝ} (hH : 0 ≤ H)
    {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) :
    letI : HeatRatio := ⟨σ,hσ,uσ.trans (by norm_num)⟩
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup)
        (K : ℝ),
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000 →
      ∀ {M : ℝ}, 0 < M → ∀ Z : ℝ, 30 ≤ Z →
      let f := largePower θ (chosenPower Z) (2*n)
      Z < (f:ℝ) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ v o : ℕ,
        ∀ᶠ A in atTop, ∃ s : Gauge W φ m B A,
          ∀ {x₀ : State}, Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) →
          let N := (⌊A⌋₊:ℝ)
          ∃ d : Board s (-A,x₀,0) N θ M,
          d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) ∧
          ∃ D D' : Set (ℕ → Ω),
          MeasurableSet D ∧ (ν₀).real D ≤ 2*Real.exp (-H*A) ∧
          MeasurableSet D' ∧ (ν₀).real D' ≤ 3*Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) ∧
          ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
          ∃ e : s.Shot y, ∀ {a₁ b₁ : ℝ}, |a₁| ≤ A → |b₁| ≤ A → ∀ x : TangentV,
            let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
            let H := trialInput x₀.2.1 (⌊A⌋₊:ℝ) x
            d.EarlierPaid hσ X H hk e Z C n v o D D' := by
  letI : HeatRatio := ⟨σ,hσ,uσ.trans (by norm_num)⟩
  filter_upwards [T_supp_early_local W φ hH hσ uσ] with β hp
  filter_upwards [hp] with B hp
  obtain ⟨q,m,K,a,c,hc,hp⟩ := hp
  refine ⟨q,m,K,?_⟩
  filter_upwards [hp] with R hp
  filter_upwards [hp] with J hp
  obtain ⟨n,hp⟩ := hp
  refine ⟨n,?_⟩
  intro θ hθ hθ' M hM Z hZ f
  obtain ⟨hf,g,hp⟩ := hp hθ hθ' hM Z hZ
  obtain ⟨C,hC,hprice⟩ := contact_price_paid hσ uσ g a n (hc n)
  refine ⟨hf,C,hC,?_⟩
  intro v o
  filter_upwards [hp v o,hprice v,eventually_ge_atTop (Real.exp 100 + 1)] with A hp hprice ha
  obtain ⟨s,hp⟩ := hp
  refine ⟨s,?_⟩
  intro x₀ hx hrun N
  obtain ⟨d,hgood,D,D',hD,hP,hD',hP',hp⟩ := hp hx hrun
  refine ⟨d,hgood,D,D',hD,hP,hD',hP',?_⟩
  intro k hk y hl hu hw
  obtain ⟨e,hp⟩ := hp hk y hl hu hw
  refine ⟨e,?_⟩
  intro a₁ b₁ ha₁ hb₁ x X D₀
  obtain ⟨hp,E₀,E₁,E₂,Y₀,Y₁,h₀',h₁,h₂,h₃,h₄,he⟩ := hp ha₁ hb₁ x
  have hd : 0 ≤ D₀ := nonneg_of_mul_nonneg_right h₀'.pos (Real.exp_pos _)
  have hn : 100 ≤ Real.log N := by
    refine (Real.le_log_iff_exp_le (zero_lt_one.trans d.fit.positive)).mpr ?_
    linarith only [ha,Nat.lt_floor_add_one A]
  have htop : Real.exp y ≤ Tangent.Radii.radius N A θ (Tangent.Radii.count N A θ) := by
    refine hu.trans ?_
    have hfinal : Tangent.Radii.radius N A θ (Tangent.Radii.count N A θ) = Real.exp (-A/100) :=
      if_neg (lt_irrefl _)
    exact ((Real.log_le_iff_le_exp (d.fit.pos hk)).mp (d.radius_upper hk)).trans_eq hfinal.symm
  have h₅ := d.masked_earlier hσ hk e hl htop hd (hc n) hp he h₀' h₁ h₂ h₃ h₄
  have h₆ := d.contact_q_positive hσ hk.le X hd hn
  intro p ι I T hI hT
  obtain ⟨Y,hY,hY'⟩ := h₅ p I T hI hT
  exact ⟨Y,hY.mono (hprice _ _ h₆.1 h₆.2),hY'⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
