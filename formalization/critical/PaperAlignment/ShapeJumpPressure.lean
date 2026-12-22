import PaperAlignment.ShapeDriftRelay
import PaperAlignment.ShapeJumpOffer
import PaperAlignment.ShapeDriftReady

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpPressureFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeJumpPressureSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpPressureBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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

def shapeWindowTerm (hk : k ≤ endIndex) (X : TangentV) (x : UnitTorus) (S : Finset ℕ)
    (ρ a b e : ℝ) :=
  ∃ Y : (ℕ → Ω) → ℝ, Allowance W ρ 128 Y a b 0 e ∧
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (ind k) → ∀ i ∈ S, ∀ hi : i ≤ k,
      d.VacantSlot hk hi z x → ∀ p ∈ Shot.cube (rad k) (M*Real.log N) x,
        ‖d.driftOldPulse hk hi X z p‖ ≤ scaling w A (r₀) X*‖Y z‖

def shapeWindowDifference (hk : k ≤ endIndex) (X : TangentV) (x : UnitTorus) (S : Finset ℕ)
    (E : Set (ℕ → Ω)) (ρ a b e : ℝ) :=
  ∃ Y : (ℕ → Ω) → ℝ, Allowance W ρ 128 Y a b 0 e ∧
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (ind k) → z ∉ E → ∀ i ∈ S, ∀ hi : i ≤ k,
      d.DeepVacant hk hi z x → ∀ p ∈ Shot.cube (rad k) (M*Real.log N) x,
        ‖d.driftOldDifference hk hi X z p‖ ≤ scaling w A (r₀) X*‖Y z‖

theorem shapeWindowCombination (g : Regime C N θ) {hk : k ≤ endIndex} {x : UnitTorus} {S : Finset ℕ}
    (hs : ∀ i ∈ S, i ≤ k) (h : ∀ i, ∀ hi : i ∈ S, d.ShapeBoxOffer hk (hs i hi) X x ρ a₁ a₂ ε) :
    d.shapeWindowTerm hk X x S ρ (S.card*a₁) (S.card*a₂) (S.card*ε) := by
  classical
  unfold ShapeBoxOffer at h
  choose! Y hY hz using h
  have hh := Allowance.finite_window S Y hY
  rw [mul_zero] at hh
  refine ⟨_,hh,?_⟩
  filter_upwards [(ae_ball_iff S.countable_toSet).mpr hz] with z hq hsafe i hi hik ha p hp
  have hu := restart_safer (h₀) (d.level_le hk hik g) hsafe
  refine (hq i hi hu ha p hp).trans ?_
  have hl := Finset.single_le_sum (f:=fun r => ‖Y r z‖) (fun _ _ => norm_nonneg _) hi
  exact mul_le_mul_of_nonneg_left (hl.trans (le_abs_self _)) (Shot.factor_pos A (r₀) w.2.1.2.1 X).le

variable {d} in
theorem shapeWindowTerm.mono {hk : k ≤ endIndex} {x : UnitTorus} {S : Finset ℕ}
    {a b e a' b' e' : ℝ} (h : d.shapeWindowTerm hk X x S ρ a b e)
    (ha : a ≤ a') (hb : b ≤ b') (he : e ≤ e') : d.shapeWindowTerm hk X x S ρ a' b' e' := by
  obtain ⟨Y,hY,hu⟩ := h
  exact ⟨Y,hY.mono ha hb le_rfl he,hu⟩

private theorem slot_count : (backWindows θ n r k).card ≤ (lag)+1 := by
  unfold backWindows
  rw [Nat.card_Icc]
  omega

theorem shapeWindowUniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B M θ : ℝ) (n r : ℕ) :
    ∀ᶠ N in atTop, ∀ {A : ℝ} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {w : Input}
      (d : Board (F₀.pinned rₛ) w N θ M) {C : ℝ} {j k l : ℕ} (hj : j < Tangent.Radii.count N A θ)
      (_hl : l ∈ between (F₀.pinned rₛ) N θ j) (hkj : k ≤ j),
      Regime C N θ → slotLag θ n r ≤ k →
      ∀ {X : TangentV} {H : ℝ}, 0 ≤ H → d.driftSlotReady X →
        (∀ i ∈ backWindows θ n r k, (shapeSensor d.room d.fit d.small (upperValue d)).rows.D i X ≤ A^(slotLag θ n r+depth θ)*H) →
        ∀ x : UnitTorus,
          d.shapeWindowTerm (hkj.trans hj.le) X x (backWindows θ n r k) (sensorRadius (F₀.pinned rₛ) l)
            (A^(slotOfferPower θ n r)*H/scaling w A (Tangent.Radii.radius N A θ 0) X)
            (Real.exp ((historyExponent m+43)*A)) (Real.exp (-37*A)) := by
  filter_upwards [shapeBoxOfferUniform W φ ψ m B M (4*slotLag θ n r),
    eventually_ge_atTop (4:ℝ),eventually_ge_atTop ((slotLag θ n r:ℝ)+1)]
      with N hc hN hn A F₀ rₛ w d C j k l hj hl hkj g hlag X H hH hready hD x
  let L := slotLag θ n r
  let S := backWindows θ n r k
  let σ := scaling w A (Tangent.Radii.radius N A θ 0) X
  have ha := (F₀.pinned rₛ).pos
  have hσ : 0 < σ := Shot.factor_pos A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X
  have hcard : (S.card:ℝ) ≤ A :=
    (Nat.cast_le.mpr (slot_count (θ:=θ) (n:=n) (r:=r) (k:=k))).trans
      (by rw [Nat.cast_add,Nat.cast_one]; exact hn.trans d.fit.low)
  have hlo : pdepth θ 32+1 ≤ k :=
    (Nat.le_add_right (pdepth θ 32+1) _).trans hlag
  have hkt := hkj.trans hj.le
  let a := A^((4*L)*5+123+(L+depth θ))*H/σ
  have hs (i) (hi : i ∈ S) : i ≤ k := (Finset.mem_Icc.mp hi).2.trans (Nat.sub_le _ _)
  have ho (i) (hi : i ∈ S) : d.ShapeBoxOffer hkt (hs i hi) X x (sensorRadius (F₀.pinned rₛ) l) a
      (Real.exp ((historyExponent m+42)*A)) (Real.exp (-38*A)) := by
    obtain ⟨hlow,hhigh⟩ := Finset.mem_Icc.mp hi
    change k - L ≤ i at hlow
    have hg : i+(pdepth θ 32+1) ≤ k := by omega
    obtain ⟨hb,hr⟩ := d.slot_compare g hkt (hs i hi) (by omega) (r:=L) (by omega)
    obtain ⟨hp,hq⟩ := d.slot_spacing g hj hl hkj hN hg
    obtain ⟨hρ,hρ'⟩ := d.slot_sensor_size hj hl
    obtain ⟨hu,hv⟩ := hready.2 i ((hs i hi).trans hkt)
    refine (hc d hkt (hs i hi) X (d.level_le hkt (hs i hi) g) hready.1 hb hr
      (hv _ hp) hρ hρ' hu hq x).mono ?_ le_rfl le_rfl
    unfold a
    refine le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hD i hi) hσ.le)
      (by positivity)) ?_
    rw [pow_add A ((4*L)*5+123) (L+depth θ)]
    unfold L σ
    exact le_of_eq (by ring)
  have he : (S.card:ℝ) ≤ Real.exp A := hcard.trans (by linarith only [Real.add_one_le_exp A])
  refine (d.shapeWindowCombination g hs ho).mono ?_ ?_ ?_
  · unfold a slotOfferPower
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    rw [pow_succ]
    unfold L σ
    ring
  · refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add]
    ring_nf
  · refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add]
    ring_nf


end Board
end Gauge
end Critical.Shield.Method.Vary
end
