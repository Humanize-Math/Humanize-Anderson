import PaperAlignment.ShapeJumpPressure
import PaperAlignment.ShapeJumpSpread

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpSelectFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeJumpSelectSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpSelectBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

local notation "R₀" => sensorRadius (F₀.pinned rₛ) l
open Shot.Thermal
local notation "ind" => level (F₀.pinned rₛ) N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

set_option Elab.async false in
/-- Each pair of points uses the same slot.  In particular the discarded
sample set is independent of the second point in the cube. -/
theorem shapeChosenOld (g : Regime C N θ) {hk : k < endIndex}
    (hN : 4 ≤ N) (hwide : 1024 ≤ N^θ) (hr : 2 ≤ θ*r) (hf : slotDepth θ n r ≤ f)
    (hl : lo+slotLag θ n r ≤ k)
    (hmeas : MeasurableSet E)
    (hbad : (ν₀).real E ≤ Real.exp (-256*((historyExponent m+63)*A)))
    (hsafe : ∀ z ∉ E, z ∈ (h₀).safe (ind k))
    (hcomp : ∀ z ∉ E, Cloud.CompactPast (F₀.pinned rₛ).grid (fun r => (h₀).mask r z)
      (ind (k+1)) n f A)
    {x : UnitTorus}
    (hPulse : d.shapeWindowTerm hk.le X x (backWindows θ n r k) ρ a₁ a₂ (Real.exp (-37*A)))
    (hDiff : d.shapeWindowDifference hk.le X x (backWindows θ n r k) E ρ a₁ a₂ (Real.exp (-37*A))) :
    Nonempty (d.shapeSpreadCell hk.le X lo x ρ (2*a₁) (2*a₂)) := by
  obtain ⟨Y,hY,hy⟩ := hPulse
  obtain ⟨Z,hZ,hz⟩ := hDiff
  have he : 2*Real.exp (-37*A) ≤ Real.exp (-22*A) := by
    have hu : 2 ≤ Real.exp A := (by linarith only [(F₀.pinned rₛ).large] : 2 ≤ A).trans (by linarith only [Real.add_one_le_exp A])
    refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith only [(F₀.pinned rₛ).pos]
  refine ⟨_, ((hY.joinTwo hZ).mono le_rfl le_rfl (Real.exp_pos _).le he),
    E,hmeas,hbad,?_⟩
  filter_upwards [hy,hz] with z h₁ h₂ hgood
  obtain ⟨i,hi,hu,ht,hv⟩ := d.slot_long g hk hN hwide hr (by omega) hf x (hcomp z hgood)
  have hs : i ∈ backWindows θ n r k := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  refine ⟨i,by omega,hi,?_⟩
  intro p hp
  have hh := hsafe z hgood
  refine (norm_sub_le _ _).trans ((add_le_add (h₁ hh i hs hi (DeepVacant.small d hv) p hp)
    (h₂ hh hgood i hs hi hv p hp)).trans_eq ?_)
  rw [← mul_add,Real.norm_of_nonneg (by positivity : 0 ≤ ‖Y z‖ + ‖Z z‖)]

def shapeWindowTest (j l o f n r : ℕ) (u H : ℝ) (X : TangentV) : Prop :=
  ∀ k, j-depth θ ≤ k → k ≤ j → ∀ hk : k < endIndex, ∀ x : UnitTorus,
    ∃ E, MeasurableSet E ∧
      (ν₀).real E ≤ Real.exp (-256*((historyExponent m+63)*A)) ∧
      (∀ z ∉ E, z ∈ (h₀).safe (ind k)) ∧
      (∀ z ∉ E, Cloud.CompactPast (F₀.pinned rₛ).grid (fun r => (h₀).mask r z)
        (ind (k+1)) n f A) ∧
      d.shapeWindowDifference hk.le X x (backWindows θ n r k) E (sensorRadius (F₀.pinned rₛ) l)
        (A^o*H/scaling w A (r₀) X) (Real.exp ((u-18)*A)) (Real.exp (-37*A))

theorem shapeWindowSelect (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B M θ : ℝ) (n r : ℕ) (hr : 2 ≤ θ*r) :
    ∀ᶠ N in atTop, ∀ {A : ℝ} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {w : Input}
      (d : Board (F₀.pinned rₛ) w N θ M) {C : ℝ} {j l f o a : ℕ} (_hj : j < Tangent.Radii.count N A θ),
      l ∈ between (F₀.pinned rₛ) N θ j → Regime C N θ →
      A^f * (F₀.pinned rₛ).grid.t 0 < (F₀.pinned rₛ).grid.t (l+1) →
      slotOfferWidth θ n r ≤ f → slotDepth θ n r ≤ f →
      slotOfferPower θ n r ≤ o → o+1 ≤ a →
      ∀ {u : ℝ}, historyExponent m + 61 ≤ u →
      ∀ {X : TangentV} {H : ℝ}, 0 ≤ H → d.driftSlotReady X →
        (∀ i, j-(slotLag θ n r+depth θ) ≤ i → i ≤ j →
          (shapeSensor d.room d.fit d.small (upperValue d)).rows.D i X ≤ A^(slotLag θ n r+depth θ)*H) →
        d.shapeWindowTest j l o f n r u H X → d.shapeSpreadHistory j l a u H X := by
  have hθ : 0 < θ := lt_of_not_ge (fun hn => by
    linarith only [hr,mul_nonpos_of_nonpos_of_nonneg hn (Nat.cast_nonneg (α:=ℝ) r)])
  filter_upwards [shapeWindowUniform W φ ψ m B M θ n r,eventually_ge_atTop (4:ℝ),
    eventually_ge_atTop (Room.startFactor B),
    (tendsto_rpow_atTop hθ).eventually (eventually_ge_atTop (1024:ℝ))]
    with N hc hN hm hwide A F₀ rₛ w d C j l f o a hj hl g ht hw hf ho ha u hu X H hH hs hd test
  have ha₀ := hN.trans d.fit.low
  have ha₁ : 1 ≤ A := by linarith
  have hσ : 0 < scaling w A (Tangent.Radii.radius N A θ 0) X :=
    Shot.factor_pos A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X
  have hpow (m n : ℕ) (hmn : m ≤ n) :
      A^m*H/scaling w A (Tangent.Radii.radius N A θ 0) X ≤
      A^n*H/scaling w A (Tangent.Radii.radius N A θ 0) X :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha₁ hmn) hH) hσ.le
  have hlate : slotLag θ n r+depth θ ≤ j := d.slot_late g hj hl (hm.trans d.fit.low) ht hw
  have hs₀ : slotLag θ n r+depth θ ≤ o := by unfold slotOfferPower at ho; omega
  intro k hk hkj hke x
  have hh (i : ℕ) (hi : i ∈ backWindows θ n r k) :
      (shapeSensor d.room d.fit d.small (upperValue d)).rows.D i X ≤ A^(slotLag θ n r+depth θ)*H := by
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    exact hd i (by omega) (by omega)
  have hy := hc d hj hl hkj g (by omega) hH hs hh x
  have hy' := hy.mono (hpow _ _ ho) (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (show historyExponent m+43 ≤ u-18 by linarith only [hu])
      (F₀.pinned rₛ).pos.le)) le_rfl
  obtain ⟨E,he,hb,hg,hc',hv⟩ := test k hk hkj hke x
  obtain ⟨c⟩ := d.shapeChosenOld g (hk:=hke) hN hwide hr hf (lo:=j-a) (by omega) he hb hg hc' hy' hv
  refine ⟨c.Y,c.localized.mono ?_ ?_ le_rfl le_rfl, c.bad,c.measurable,c.price,c.recovery⟩
  · refine (mul_le_mul_of_nonneg_right (show 2 ≤ A by linarith) (by positivity)).trans ?_
    exact le_trans (le_of_eq (by rw [pow_succ];ring)) (hpow _ _ ha)
  · have hh : 2 ≤ Real.exp A := by linarith only [ha₀, Real.add_one_le_exp A]
    refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add]
    ring_nf


end Board
end Gauge
end Critical.Shield.Method.Vary
end
