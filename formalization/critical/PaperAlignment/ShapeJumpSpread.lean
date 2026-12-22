import PaperAlignment.ShapeJumpWitness
import Critical.SpatialRestartAggregate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpSpreadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {j : ℕ}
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
open ShapeGauges
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board (F₀.pinned rₛ) w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => F₀.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => F₀.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level (F₀.pinned rₛ) N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance shapeJumpSpreadSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpSpreadBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

variable {r : ℕ} {b₁ b₂ : ℝ}
local notation "ε₀" => Real.exp (-22*A)
local notation "volumePrice" => (2*(|M*Real.log N|+1))^4

/-- A spatially distributed bound on the earlier contribution. Different
terms in the majorant can be centered at different points of the torus. -/
structure shapeSpreadCell (hk : k ≤ endIndex) (X : TangentV) (lo : ℕ) (x : UnitTorus)
    (ρ b₁ b₂ : ℝ) where
  Y : (ℕ → Ω) → ℝ
  localized : Allowance W ρ 128 Y b₁ b₂ (ε₀) (ε₀)
  bad : Set (ℕ → Ω)
  measurable : MeasurableSet bad
  price : (ν₀).real bad ≤ Real.exp (-256*((historyExponent m+63)*A))
  recovery : ∀ᵐ z ∂ν₀, z ∉ bad →
    ∃ i, lo ≤ i ∧ ∃ hi : i ≤ k,
      ∀ p ∈ Shot.cube (rad k) (M*Real.log N) x,
        ‖d.driftOldPulse hk hi X z p - d.driftOldDifference hk hi X z p‖ ≤
          scaling w A (r₀) X * ‖Y z‖

theorem shapeIntegralPrice (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV)
    (z : ℕ → Ω) (x : UnitTorus) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ p ∈ Shot.cube (rad k) (M*Real.log N) x,
      ‖d.driftOldPulse hk hi X z p - d.driftOldDifference hk hi X z p‖ ≤ scaling w A (r₀) X*C) :
    ‖d.shapeOldIntegral hk hi X x z‖/scaling w A (r₀) X ≤ (volumePrice)*C := by
  let R := Tangent.Radii.radius N A θ k
  let σ := scaling w A (r₀) X
  have hs : 0 < σ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have ht : 0 < R := d.fit.pos hk
  unfold shapeOldIntegral
  rw [div_le_iff₀ hs, norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (R^8)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((norm_setIntegral_le_of_norm_le_const
    (C:=σ*C) (measure_lt_top _ _) ?_).trans (mul_le_mul_of_nonneg_left
      (Shot.cube_volume ht (M*Real.log N) x) (by positivity : 0 ≤ σ*C)))
    (by positivity : 0 ≤ (R^8)⁻¹)).trans_eq ?_
  · intro p hp
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (h p hp)
  field_simp
  ring

variable {b₁ b₂ : ℝ}

set_option Elab.async false in
theorem shapeSpreadWitness {hk : k ≤ endIndex} {x : UnitTorus}
    (h : d.shapeSpreadCell hk X lo x ρ b₁ b₂) (hr : d.DriftReserve)
    (hl : lo ≤ k) (h₁ : (volumePrice)*b₁ ≤ a₁/2) (h₂ : (volumePrice)*b₂ ≤ a₂/2)
    (he : (volumePrice)*((ε₀)+(ε₀)) ≤ Real.exp (-16*A)/2) :
    d.shapeOldWitness hk X lo x ρ a₁ a₂ := by
  obtain ⟨F,Q,hF,hQ,hf⟩ := h.localized
  obtain ⟨D,hD,hd⟩ := d.driftMixed_envelope hr hk le_rfl X
  have hb := (hD.short _ h.price).indicator h.measurable
  rw [←Real.exp_add,show (historyExponent m+41)*A + -((historyExponent m+63)*A) =
    -22*A by ring] at hb
  have hv : 0 ≤ (volumePrice) := by positivity
  have h₃ : (volumePrice)*(ε₀) ≤ Real.exp (-16*A) :=
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) hv).trans he).trans
      (half_le_self (Real.exp_pos _).le)
  have hc := (hQ.norm.add hb.norm (by decide)).scale (volumePrice)
  rw [Real.norm_of_nonneg hv] at hc
  refine ⟨_,_,(hF.scale hv).mono h₁ h₂ h₃,hc.mono he,?_⟩
  filter_upwards [h.recovery,hf,hd] with z hz ht hu
  rw [smul_eq_mul,norm_mul,Real.norm_of_nonneg hv,norm_mul,Real.norm_of_nonneg hv,
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),←mul_add]
  by_cases hx : z ∈ h.bad
  · refine ⟨k,hl,le_rfl,?_⟩
    rw [Set.indicator_of_mem hx]
    refine le_trans (d.shapeIntegralPrice hk le_rfl X z x (norm_nonneg (D z))
      (fun p _ => by rw [←d.driftOld_report]; exact hu p)) ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (norm_nonneg _)
      (le_add_of_nonneg_left (norm_nonneg _))) hv
  obtain ⟨i,hlo,hi,hp⟩ := hz hx
  refine ⟨i,hlo,hi,(d.shapeIntegralPrice hk hi X z x (norm_nonneg _) hp).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (ht.trans
    (add_le_add le_rfl (le_add_of_nonneg_right (norm_nonneg _)))) hv

def shapeSpreadHistory (j l r : ℕ) (u H : ℝ) (X : TangentV) :=
  ∀ k, j-depth θ ≤ k → k ≤ j → ∀ hk : k < endIndex, ∀ x : UnitTorus,
    Nonempty (d.shapeSpreadCell hk.le X (j-r) x (sensorRadius (F₀.pinned rₛ) l)
      (A^r*H/scaling w A (r₀) X) (Real.exp ((u-17)*A)))

private theorem response_powers {a : ℝ} (ha : 1 ≤ a) (b : ℝ) :
    Real.exp a * Real.exp ((b-17)*a) ≤ Real.exp ((b-15)*a)/2 ∧
    Real.exp a * (Real.exp (-22*a)+Real.exp (-22*a)) ≤ Real.exp (-16*a)/2 := by
  have he : 2 ≤ Real.exp a := by linarith only [ha,Real.add_one_le_exp a]
  constructor
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
    rw [←Real.exp_add,←Real.exp_add]
    ring_nf
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),←two_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le) (Real.exp_pos _).le)
    he (by norm_num) (by positivity)).trans ?_
  rw [←Real.exp_add,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith only [ha]

theorem shapeSpreadRecover (hr : d.DriftReserve)
    (hC : (2*(|M*Real.log N|+1))^4 ≤ A^12) (hA : A^12 ≤ Real.exp A)
    (hd : depth θ ≤ r) (hh : 0 ≤ H) (h : d.shapeSpreadHistory j l r u H X) :
    d.shapeOldWindows j l (j-r) u (A^(r+13)*H/(σ₀)) X := by
  intro k hk hk' hke x
  obtain ⟨c⟩ := h k hk hk' hke x
  have he : 2 ≤ A := by linarith only [(F₀.pinned rₛ).large]
  have hs : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have ha := (F₀.pinned rₛ).pos
  have ht := response_powers (by linarith only [he] : 1 ≤ A) u
  refine d.shapeSpreadWitness c hr (by omega) ?_
    ((mul_le_mul_of_nonneg_right (hC.trans hA) (Real.exp_pos _).le).trans ht.1)
    ((mul_le_mul_of_nonneg_right (hC.trans hA) (by positivity)).trans ht.2)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hC (by positivity)) he
    (by norm_num) (by positivity)).trans_eq ?_
  rw [pow_add]
  ring


end Board
end Gauge
end Critical.Shield.Method.Vary
end
