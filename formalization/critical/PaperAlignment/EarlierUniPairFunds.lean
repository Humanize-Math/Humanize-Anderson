import PaperAlignment.EarlierUniRelative

/-! The pair price keeps the common input difference separate from exponentially damped sample terms. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniPairFundsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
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


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

local notation "EP" => Op × Input × (ℕ → Op)
local notation "CRow" => C(UnitTorus,ℝ)
local notation "obs" => s.grid.firstFace y
local notation "n₀" => (⌊A⌋₊:ℝ)
variable {v : ℕ → Ω} {X : TangentV} {O : EP}
variable {σ : ℝ} {a : EarlierDrift} {x : UnitTorus} {p : PT}
open SignedKernel

open Alarm.OffBall Alarm.Selection
variable {κ G Y m₀ D δ ξ F c Z γ S U J₀ : ℝ} {w₀ z z' : ℕ → Ω} {H : Finset ℕ}
variable {b : UnitTorus} {d} {e}
local notation "jt" => s.grid.t (j+1)

variable {ω T E α C' : ℝ} {O' : EP}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
local notation "t₀" => s.grid.t (j+1)

variable {hσ : 0 < σ} {g : EarlierDrift}

theorem uni_input_cost {hi : i ≤ endIndex} (hσ : 0 < σ) (hσ' : σ ≤ 1/32)
    (hy : Real.exp y ≤ 1) (hw : (d.site hi).S ≤ (Real.exp y)^2) :
    let b := d.site hi
    let r := Real.exp y
    pulsePrice (r^2) b.S (a.L*A^2) A a.κ * (Real.exp (2*a.κ) *
      focusRms b.positive O.1 1 x (A^3*r) a.κ) ≤ d.uniProbe hσ hi x y a O := by
  let b := d.site hi
  let r := Real.exp y
  have hr : 0 < r := Real.exp_pos y
  have ha := s.pos
  have hA : 1 ≤ A := by linarith only [s.large]
  have hb : b.S ≤ 1 := hw.trans (pow_le_one₀ hr.le hy)
  have ht : Real.sqrt (b.S/2) ≤ A^3*r := (Real.sqrt_le_iff.mpr
    ⟨hr.le,(half_le_self b.positive.le).trans hw⟩).trans
      (le_mul_of_one_le_left hr.le (one_le_pow₀ hA))
  have hp := strip_warm_paid a.hκ b.positive hb hr
    (by positivity : 0 < A^3) ht hσ hσ' O.1 (by norm_num : (0:ℝ) < 1)
      (Real.exp_pos (2*a.κ)).le (x,x) a.L A
  rw [one_mul] at hp
  exact hp

theorem uni_loss_cover {hi : i ≤ endIndex} :
    let b := d.site hi
    pulseLoss ((Real.exp y)^2) b.S (a.L*A^2) A a.γ *
      (b.S*‖O.1‖) ≤ d.uniLoss hi y a O := by
  intro b
  have hb := b.positive
  exact le_mul_of_one_le_left (by unfold pulseLoss;positivity) (Real.one_le_exp_iff.mpr s.pos.le)

theorem uni_relative_fund {hi : i ≤ endIndex} (hσ : 0 < σ) (hσ' : σ ≤ 1/32)
    (hy : Real.exp y ≤ 1) (hw : (d.site hi).S ≤ (Real.exp y)^2)
    (hE : 0 < E) {Y Y' : ℝ} (hY : d.uniLoss hi y g O ≤ Y) (hY' : d.uniLoss hi y g O' ≤ Y') :
    d.uniRelative hi O O' x (Real.exp y) g.L g.κ g.γ E ≤
      3 * ((d.uniProbe hσ hi x y g O + d.uniProbe hσ hi x y g O' +
        (d.uniProbe hσ hi x y g (O-O') + (Y + Y'))/E) / (Real.exp y)^2) := by
  have hp (U : EP) := uni_input_cost (x:=x) (O:=U) (a:=g) hσ hσ' hy hw
  have hu := add_le_add (hp (O-O')) (add_le_add (uni_loss_cover.trans hY) (uni_loss_cover.trans hY'))
  have hh := add_le_add (add_le_add (hp O) (hp O')) (div_le_div_of_nonneg_right hu hE.le)
  unfold uniRelative focusUnit
  dsimp only
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) hh)
    (sq_nonneg _)) (by norm_num)
  simp only [Prod.fst_sub]
  ring

def uniPairValue (d : Board s w N θ M) (hσ : 0 < σ) (hi : i ≤ endIndex) (x : UnitTorus) (y : ℝ)
    (a g : EarlierDrift) (O O' : EP) (Y Y' E : ℝ) :=
  let V (t : EarlierDrift) (Q : EP) := d.uniProbe hσ hi x y t Q
  V g (O-O') + (E*(V a O + V g O) + Y + (E*(V a O' + V g O') + Y'))

theorem uni_pair_arith {B V B' W J E D D' r : ℝ}
    (hB : 0 ≤ B) (hV : 0 ≤ V) (hB' : 0 ≤ B') (hW : 0 ≤ W) (hJ : 0 ≤ J)
    (hD : 0 ≤ D) (hD' : 0 ≤ D') (hE : 0 < E) (he : E ≤ 1) (hr : 0 < r) (hr' : r ≤ 1) :
    let T := J+(E*(B+V)+D+(E*(B'+W)+D'))
    let Z := 3 * ((T/E)/r^2)
    0 ≤ T ∧ 0 ≤ Z ∧ (B+D)/r^2 ≤ Z ∧ (B'+D')/r^2 ≤ Z ∧
    3 * ((V+W+(J+(D+D'))/E)/r^2) ≤ Z ∧ D ≤ Z*E ∧ D' ≤ Z*E := by
  intro T Z
  have hT : 0 ≤ T := by unfold T; positivity
  have hZ : 0 ≤ Z := by unfold Z;positivity
  have h₁ : B+D ≤ T/E := (le_div_iff₀ hE).mpr (by
    unfold T
    linarith only [hJ,hD',mul_nonneg hE.le hV,mul_nonneg hE.le (add_nonneg hB' hW),
      mul_le_of_le_one_right hD he])
  have h₂ : B'+D' ≤ T/E := (le_div_iff₀ hE).mpr (by
    unfold T
    linarith only [hJ,hD,mul_nonneg hE.le hW,mul_nonneg hE.le (add_nonneg hB hV),
      mul_le_of_le_one_right hD' he])
  have h₃ : V+W+(J+(D+D'))/E ≤ T/E := (le_div_iff₀ hE).mpr (by
    rw [add_mul,div_mul_cancel₀ _ hE.ne']
    unfold T
    linarith only [mul_nonneg hE.le (add_nonneg hB hB')])
  have hu : (T/E)/r^2 ≤ Z := le_mul_of_one_le_left (by positivity) (by norm_num)
  have ht := ((le_div_iff₀ (by positivity : 0 < r^2)).mpr
    (mul_le_of_le_one_right (div_nonneg hT hE.le) (pow_le_one₀ hr.le hr'))).trans hu
  exact ⟨hT,hZ,(div_le_div_of_nonneg_right h₁ (sq_nonneg _)).trans hu,
    (div_le_div_of_nonneg_right h₂ (sq_nonneg _)).trans hu,
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₃ (sq_nonneg _)) (by norm_num),
    (div_le_iff₀ hE).mp ((div_le_div_of_nonneg_right (by unfold T; linarith only [hJ,hD',mul_nonneg hE.le (add_nonneg hB hV),mul_nonneg hE.le (add_nonneg hB' hW)] : D ≤ T) hE.le).trans ht),
    (div_le_iff₀ hE).mp ((div_le_div_of_nonneg_right (by unfold T; linarith only [hJ,hD,mul_nonneg hE.le (add_nonneg hB hV),mul_nonneg hE.le (add_nonneg hB' hW)] : D' ≤ T) hE.le).trans ht)⟩


end Board
end Gauge
end Critical.Shield.Method.Vary
end