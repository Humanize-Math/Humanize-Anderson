import Critical.TangentDuoPlateChord
import Critical.SpatialRestartTwo

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartPlateDeltaFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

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



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance plateDeltaSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance plateDeltaBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

variable {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] {κ Y : ℝ}
local notation "Z₀" => (ℕ → Ω)

section
local notation "η₁" => (1/100000000 : ℝ)

private theorem delta_multiplier
    {S H Z T V U Y : ℝ} (hA : 16 ≤ A) (ha : 0 ≤ a)
    (hS : 0 < S) (hS' : S ≤ 1) (hU : U ≤ Real.exp (c*A)) (hV : V ≤ a*Y)
    (hH : 0 ≤ H) (hY : 0 ≤ Y) (hL : 0 < L)
    (hγ : c+51 ≤ γ*A) (hL' : 3*L^2 ≤ Real.exp A)
    (hZ : Z ≤ Real.exp (A^(1/2:ℝ))/S^3)
    (ht : T ≤ Z*(a*H) + 3*(L/S)*((L/S)*Real.exp (-(γ*A^2)))*(V+U*(a*H))) :
    S^3*T ≤ a*(2*Real.exp (A^(1/2:ℝ))*H + Real.exp (-((c+50)*A))*Y) := by
  let X := Real.exp (A^(1/2:ℝ))
  have hA₁ : 0 < A := by linarith
  have h₀ : 0 ≤ 3*(L/S)*((L/S)*Real.exp (-(γ*A^2))) := by positivity
  have hu : 0 ≤ a*H := mul_nonneg ha hH
  have he : S*(3*L^2)*Real.exp (-(γ*A^2)) ≤ Real.exp (-((c+50)*A)) := by
    refine (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (by positivity) hS').trans hL') (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hγ hA₁.le]
  have hu' : Real.exp (-((c+50)*A))*Real.exp (c*A) ≤ X := by
    unfold X
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith only [hA,show 0 ≤ A^(1/2:ℝ) by positivity]
  refine (mul_le_mul_of_nonneg_left (ht.trans (add_le_add
    (mul_le_mul_of_nonneg_right hZ hu)
    (mul_le_mul_of_nonneg_left (add_le_add hV (mul_le_mul_of_nonneg_right hU hu)) h₀)))
    (pow_nonneg hS.le _)).trans ?_
  calc
    _ = X*(a*H) + S*(3*L^2)*Real.exp (-(γ*A^2))*(a*Y+Real.exp (c*A)*(a*H)) := by
      unfold X
      field_simp
      ring
    _ ≤ X*(a*H) + Real.exp (-((c+50)*A))*(a*Y+Real.exp (c*A)*(a*H)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right he (by positivity))
    _ ≤ _ := by
      change _ ≤ a*(2*X*H + _)
      linarith only [mul_le_mul_of_nonneg_right hu' hu]

local notation "factor₁" => Shot.factor A (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X

private theorem delta_operator (hA : 16 ≤ A) (hi : b.PanelWide i X v (factor₁) (Real.exp A*(factor₁)) c)
    (hk : b.PanelWide k X v (factor₁) (Real.exp A*(factor₁)) c)
    (hl : l ≤ s.grid.k) :
    ∃ Z : (ℕ → Ω) → ℝ, Bound ν₀ 128 Z (Real.exp ((c+3)*A)) ∧
      ∀ᵐ z ∂ν₀, ‖b.terminalDelta i k X l z‖ ≤ (factor₁)*Z z := by
  let a := (factor₁)
  have ha : 0 < a := Shot.factor_pos _ _ _ _
  have hx := (hk.2 l hl).sub (hi.2 l hl) (by decide)
  obtain ⟨Y,hY,hy⟩ := hx
  have hh : Bound ν₀ 128 (fun z => a⁻¹ • Y z) (Real.exp ((c+3)*A)) := by
    apply ((hY.limit (by decide : 128 ≤ (256:ℕ))).scale a⁻¹).mono
    rw [Real.norm_of_nonneg (inv_nonneg.mpr ha.le),inv_mul_le_iff₀ ha]
    have he : 4 ≤ Real.exp (2*A) := by linarith only [Real.add_one_le_exp (2*A),hA]
    refine le_trans (b:=4*(Real.exp (c*A)*(Real.exp A*a))) (le_of_eq (by unfold a; ring)) ?_
    refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ Real.exp (c*A)*(Real.exp A*a))).trans_eq ?_
    rw [mul_comm a];simp only [← mul_assoc,←Real.exp_add];ring_nf
  refine ⟨_,hh,?_⟩
  filter_upwards [hy] with z hz
  change _ ≤ a*(a⁻¹ • Y z)
  rw [smul_eq_mul,←mul_assoc,mul_inv_cancel₀ ha.ne',one_mul,←b.earlier_delta i k X v]
  exact hz

/-- Uniform displacement within a full cube. The charge at the center
dominates every pair of evaluation points. -/
theorem whole_delta
    (hd : DecisionJets W φ m B) (v : Input) (hi : i ≤ k)
    (r : s.Shot y) (hn : 1 ≤ (⌊A⌋₊:ℝ))
    {D : ℕ} (hg : b.TerminalRadii k i (head₁) D
      (pulseRadius s (head₁) (h.contact r.bound r.arc).S+A^2*Real.exp y))
    (hA : 16 ≤ A) (hγ : 0 < γ) (hL : 0 < L)
    (hγ' : c+51 ≤ γ*A) (hL' : 3*L^2 ≤ Real.exp A)
    (hp : let a := h.contact r.bound r.arc
          ∀ z x, TerminalLeg a z (normalPulse a) x A L γ)
    (hU : ∀ z, ‖h.jointRate (π₁) (head₁) z‖ ≤ Real.exp (c*A))
    (h₁ : b.PanelWide i X v (factor₁) (Real.exp A*(factor₁)) c)
    (h₂ : b.PanelWide k X v (factor₁) (Real.exp A*(factor₁)) c)
    {E : Set (ℕ → Ω)}
    (he : ∀ᵐ z ∂(ν₀).restrict (h.safe (head₁)), z ∉ E → ∀ p : Ends,
      let a := h.contact r.bound r.arc
      ‖h.heatLine a (head₁) z (normalPulse a) p‖ ≤ Real.exp (A^(1/2:ℝ))/a.S^3)
    (x : UnitTorus) :
    ∃ Z : (ℕ → Ω) → ℝ, Bound ν₀ 128 Z (Real.exp ((c+3)*A)) ∧
    ∀ᵐ z ∂ν₀, z ∈ h.safe (head₁) → z ∉ E →
      ∀ p : Ends, dist p.2 x ≤ A^2*Real.exp y →
      let a := h.contact r.bound r.arc
      ‖Reading.report a.positive (b.earlierMark k X v (factor₁) r z) p -
        Reading.report a.positive (b.earlierMark i X v (factor₁) r z) p‖ ≤
      (factor₁)*(2*Real.exp (A^(1/2:ℝ))*‖b.hitSum k X i D x z‖ + Real.exp (-((c+50)*A))*‖Z z‖) := by
  let a := h.contact r.bound r.arc
  have ha := a.positive
  have hf := Shot.factor_pos A (r₀) w.2.1.2.1 X
  obtain ⟨Z,hZ,hz⟩ := b.delta_operator hA h₁ h₂ r.bound
  obtain ⟨_,hs,hu⟩ := hd h r.bound
  refine ⟨Z,hZ,?_⟩
  filter_upwards [hz,b.whole_silent (normalPulse a) X hi r.bound r.arc hn x hg hγ hL hp,
    b.slice_bound k X i D x, (ae_restrict_iff' (h.safe_meas r.bound)).mp he]
    with z hq hb hy hfee
  intro hzs hze p hy'
  have hg' := hzs
  rw [←hs] at hg'
  have hsil := hb (h.frozenSafe_good hg') (hu _ z) p hy'
  have hm := (norm_nonneg _).trans hy
  have hdelta := b.terminal_report_delta i k X v r p z
  dsimp only at hdelta ⊢
  rw [Real.norm_of_nonneg hm,hdelta,norm_neg,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg ha.le 3)]
  exact delta_multiplier hA hf.le ha (h.observation_time r.bound r.arc) (hU z)
    (hq.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hf.le)) hm (norm_nonneg _)
    hL hγ' hL' (hfee hzs hze p) hsil

end
end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

