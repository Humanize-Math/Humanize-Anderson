import PaperAlignment.ShapeJumpGuard
import PaperAlignment.ShapeSolveGates
import Critical.TangentSlotHistory
import Critical.AnnulusBallLift
import PaperAlignment.ShapeMovedFull

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpPastFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeJumpPastSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpPastBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual

def shapePastSlope (hj : j ≤ endIndex) (X : TangentV) (l : ℕ) (z : ℕ → Ω) (x : UnitTorus) :=
  ‖(h₀).vectorRate l z (arcDirectionAt (r₀) w.2.1.2.1 X) (totalMotion d hj X l z) x‖

theorem shapePastEnvelope (hj : j ≤ endIndex) (hl : l < (F₀.pinned rₛ).grid.k)
    (hp : RateProbes (F₀.pinned rₛ) K) {U V : ℝ}
    (hv : ‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖*(F₀.pinned rₛ).reserve ≤ U)
    (hi : Capped ν₀ 128 (inputJet (h₀) (r₀) X l) V)
    (hf : Capped ν₀ 128 (fedValue d hj X l) V) :
    ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ 128 Y (sensorCost q K * t₀ * (U+(V+V))) ∧
      ∀ᵐ z ∂ν₀, ∀ x : UnitTorus, d.shapePastSlope hj X l z x ≤ Y z := by
  obtain ⟨Y,hY,hy⟩ := hi.add hf (by decide)
  have hu := (mul_nonneg (norm_nonneg _) (F₀.pinned rₛ).reserve_pos.le).trans hv
  have ht : 0 ≤ sensorCost q K * t₀ := mul_nonneg (sensorCost_nn q K) ((F₀.pinned rₛ).grid.pos (l+1)).le
  have hh := ((Bound.constant (Real.norm_of_nonneg hu).le).add hY.norm (by decide)).scale
    (sensorCost q K * t₀)
  rw [Real.norm_of_nonneg ht] at hh
  refine ⟨_,hh,?_⟩
  filter_upwards [hy] with z hz
  intro x
  exact (h₀).kinetic_sensor (D:=totalMotion d hj X l z) (v:=arcDirectionAt (r₀) w.2.1.2.1 X) hl z hp (hv.trans (le_add_of_nonneg_right (norm_nonneg _)))
    (hz.trans ((Real.le_norm_self _).trans (le_add_of_nonneg_left hu))) x

theorem shapePastHigh (hj : j ≤ endIndex) (hl : l < (F₀.pinned rₛ).grid.k)
    (hp : RateProbes (F₀.pinned rₛ) K) (hh : ShapeGauges.Move.Full d X 128 H c)
    (hm : sensorCost q K ≤ Real.exp A) (ha : (F₀.pinned rₛ).Account (Real.exp (2*A))) :
    ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ 128 Y (Real.exp ((c+10)*A)*H) ∧
      ∀ᵐ z ∂ν₀, ∀ x : UnitTorus, d.shapePastSlope hj X l z x ≤ Y z := by
  let v := forward (r₀) w.2.1.2.1 X
  have hc : 0 ≤ Real.exp (c*A)*H := (norm_nonneg v).trans hh.1
  have hv : ‖kinetic v.2.1‖ ≤ ‖v‖ :=
    (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
  let b := ‖v‖*(F₀.pinned rₛ).reserve
  have hb : 0 ≤ b := mul_nonneg (norm_nonneg _) (F₀.pinned rₛ).reserve_pos.le
  obtain ⟨Y,hY,hy⟩ := d.shapePastEnvelope hj hl hp (X:=X)
    (mul_le_mul_of_nonneg_right hv (F₀.pinned rₛ).reserve_pos.le) (hh.2.1 l hl.le) (hh.2.2 hj l hl.le)
  refine ⟨Y,hY.mono ?_,hy⟩
  have ht := (mul_le_of_le_one_right (sensorCost_nn q K) ((F₀.pinned rₛ).grid.unit _ hl)).trans hm
  have hs : (F₀.pinned rₛ).reserve ≤ Real.exp (8*A) := by
    refine ha.reserve.trans_eq ?_
    rw [←Real.exp_nat_mul]
    push_cast
    ring_nf
  have h₁ := mul_le_mul hh.1 hs (F₀.pinned rₛ).reserve_pos.le hc
  have hd := (F₀.pinned rₛ).pos
  have h₂ : Real.exp (8*A)+2 ≤ Real.exp (9*A) := by
    rw [show 9*A=8*A+A by ring,Real.exp_add]
    have h₃ : 3 ≤ Real.exp A := by linarith only [(F₀.pinned rₛ).large,Real.add_one_le_exp A]
    nlinarith only [Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 8*A),h₃]
  refine (mul_le_mul ht (add_le_add h₁ le_rfl) (by exact add_nonneg hb (add_nonneg hc hc))
    (Real.exp_pos _).le).trans ?_
  refine le_trans (b:=Real.exp A*(Real.exp (9*A)*(Real.exp (c*A)*H))) ?_ (le_of_eq ?_)
  · refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right h₂ hc)) (Real.exp_pos _).le
    ring
  rw [←mul_assoc,←mul_assoc,←Real.exp_add,←Real.exp_add]
  ring_nf


local notation "load₀" => Tangent.Match.ShapeSolve.Sensor.rows (shapeSensor d.room d.fit d.small (upperValue d))
private theorem shape_weight (p : Tangent.Budget) (ha : 1 ≤ A)
    (hg : 1 ≤ p.a) (hc : p.A ≤ A) (hj : j ≤ p.J) (hk : k ≤ j) :
    p.W k ≤ A^(j-k)*p.W j := by
  induction j with
  | zero =>
    have : k = 0 := by omega
    subst k
    simp
  | succ j ih =>
    rcases eq_or_lt_of_le hk with rfl|hk
    · simp
    have hu := p.weight j (Nat.le_of_succ_le hj)
    have hv := p.weight _ hj
    have he := (le_mul_of_one_le_left hu.le hg).trans ((p.force j hj).trans
      (mul_le_mul_of_nonneg_right hc hv.le))
    refine (ih (Nat.le_of_succ_le hj) (Nat.le_of_lt_succ hk)).trans ?_
    rw [show j+1-k=j-k+1 by omega,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left he (pow_nonneg (zero_le_one.trans ha) _)


def shapeRequest (p : Tangent.Budget) (ε : ℝ) (x X : TangentV) (i : ℕ) :=
  p.W i * (Readings.size ε x + peak p ((load₀).series X))

theorem shapeSlotRequest (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (x X : TangentV) (hj : j ≤ endIndex)
    {r : ℕ} (hi : j-r ≤ k) (hk : k ≤ j) :
    let z := h.geometry d.fit hg hq
    let p := z.budget h.ready
    d.shapeRequest p z.size x X k ≤ A^r * d.shapeRequest p z.size x X j := by
  intro z p
  have ha := d.fit.positive.le.trans d.fit.low
  have hu : p.A ≤ A := by
    refine le_trans (b:=N) ?_ d.fit.low
    exact (le_self_pow₀ p.large (by decide : 10 ≠ (0:ℕ))).trans
      (z.small.trans (Real.rpow_le_self_of_one_le d.fit.positive.le (by norm_num)))
  have ht := shape_weight p ha z.factor hu hj hk
  have hw : p.W k ≤ A^r * p.W j :=
    ht.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by omega)) (p.weight _ hj).le)
  have he := Blocks.le_peak (p := p) (s := (load₀).series X) 0 (Nat.zero_le _)
  rw [p.origin,mul_one] at he
  have hp := (show 0 ≤ (load₀).D 0 X from ENNReal.toReal_nonneg).trans he
  have hz : 0 ≤ z.size := by
    change 0 ≤ w.2.1.2.1 * N^(-1/50:ℝ)
    have hn := zero_lt_one.trans_le h.ready.large
    positivity
  have hm : 0 ≤ Readings.size z.size x :=
    add_nonneg (mul_nonneg (abs_nonneg _) hz) (expense_nonneg _ _ _)
  unfold shapeRequest
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (add_nonneg hm hp)


variable {L' : ℝ} {r : ℕ}
theorem shapeGateFromGuard (hi : i ≤ endIndex) (X : TangentV)
    (hk : k < (F₀.pinned rₛ).grid.k) (hl : l ≤ endIndex) (hs : d.SafeCost)
    (hp : RateProbes (F₀.pinned rₛ) K) (hm : sensorCost q K ≤ Real.exp A)
    (ha : (F₀.pinned rₛ).Account (Real.exp (2*A)))
    (hH : 0 ≤ H) (hy : ShapeGauges.Move.Full d X 128 H (historyExponent m+52))
    (hF : Guard (d.pointLaw l) ((h₀).touch k) (d.shapePastSlope hi X k) L)
    (he : E ⊆ (h₀).safe k) (hL : L+H ≤ L') (x : UnitTorus) (R : ℝ) :
    ShapeGauges.GateVector d X hi E k x R L' := by
  let T := (crudePrice m + 2)*A/128
  have ht : (ν₀).real ((h₀).safe (level (F₀.pinned rₛ) N θ l))ᶜ ≤ Real.exp (-128*T) :=
    (hs _ hl).trans_eq (congrArg Real.exp (by unfold T; ring))
  have hl' : level (F₀.pinned rₛ) N θ l ≤ (F₀.pinned rₛ).grid.k := ((F₀.pinned rₛ).scheduled d.fit d.small hl).bound
  obtain ⟨Y,hY,hu'⟩ := d.shapePastHigh hi hk hp hy hm ha
  have hu := ae_restrict_of_ae (s:=((h₀).safe k)) hu'
  obtain ⟨V,hV,hv,hb,hc,hd⟩ := extend_guard hF hY hu ((h₀).safe_meas hl') ht
  have hw : Real.exp ((historyExponent m + 52 + 10)*A)*H*Real.exp (-(7*T)) ≤ H := by
    rw [mul_right_comm,←Real.exp_add]
    refine mul_le_of_le_one_left hH (Real.exp_le_one_iff.mpr ?_)
    unfold T
    have hu := mul_le_mul_of_nonneg_right (crudePrice_history m) (F₀.pinned rₛ).pos.le
    have hz := mul_nonneg (historyExponent_nonneg m) (F₀.pinned rₛ).pos.le
    linarith only [hu,hz,(F₀.pinned rₛ).pos]
  have hlim := (add_le_add_left hw L).trans hL
  have hν : (ν₀).restrict E ≤ (ν₀).restrict ((h₀).safe k) :=
    Measure.restrict_mono he le_rfl
  refine ⟨(hc x).pos.trans hlim,V,hV,hv,hb,?_,?_⟩
  · intro y
    simpa using (((hc y).mono hlim).mono_measure hν).upper
  filter_upwards [ae_mono hν hd] with z hz a _ hm u hu
  exact hz u ((h₀).touched k z a u hm hu)

def shapeActiveViews (p : Tangent.Budget) (ε : ℝ) (x X : TangentV) (b : ℕ) : Prop :=
  ∀ j, ∀ hj : j < endIndex, ∀ k ∈ between (F₀.pinned rₛ) N θ j,
    ∀ i, ∀ hi : i ≤ j+1, j ≤ i+b →
      Guard (d.pointLaw (j+1)) ((h₀).touch k)
        (d.shapePastSlope (hi.trans hj) X k)
        (Real.exp (A/32000)*d.shapeRequest p ε x X j)

theorem shapePast (hs : d.SafeCost)
    (hp : RateProbes (F₀.pinned rₛ) K) (hm : sensorCost q K ≤ Real.exp A)
    (ha : (F₀.pinned rₛ).Account (Real.exp (2*A)))
    (hr : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (x X : TangentV) (hj : j+1 < endIndex)
    (hcover : Real.exp (A/32000)*A^(2*n*r+1)+1 ≤ Real.exp (A/8000)) :
    let z := hr.geometry d.fit hg hq
    let p := z.budget hr.ready
    let H := d.shapeRequest p z.size x X (j+1)
    ShapeGauges.Move.Full d X 128 H (historyExponent m+52) →
    d.shapeActiveViews p z.size x X (2*n*r+1) → ShapeGauges.PastView d n r X hj H := by
  intro z p H hy hv l hl b _ _ y i hi hgap hi' E k hk
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hy.1) (Real.exp_pos _)
  obtain ⟨hl₁,hl₂⟩ := Finset.mem_Ico.mp hk
  obtain ⟨a,hai,haj,ha'⟩ := slot_interval (i:=i) (j:=j+1) (N:=N) (θ:=θ) (F₀.pinned rₛ) hl₁
    (hl₂.trans_le hl.2) (by omega)
  have he : a < endIndex := haj.trans_lt hj
  have hh := hv a he k ha' i (show i ≤ a+1 by omega) (by omega)
  have hw : E ⊆ (h₀).safe k := fun z hz => Shot.later_safe (h₀) hl₂.le hz.1.1
  refine d.shapeGateFromGuard hi' X (d.between_lt he ha') he hs hp hm ha hH hy hh hw ?_ _ _
  have hx := d.shapeSlotRequest hr hg hq x X hj.le (r:=2*n*r+1) (by omega : j+1-(2*n*r+1) ≤ a) haj
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le) H) ?_
  simpa only [add_mul,one_mul,mul_assoc] using mul_le_mul_of_nonneg_right hcover hH


end Board
end Gauge
end Critical.Shield.Method.Vary
end
