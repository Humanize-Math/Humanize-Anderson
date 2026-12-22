import Critical.TransitFixedSingle
import Critical.TransitFixedNested
import Critical.TransitHeatCascade
 
noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body RealAxis
open Method Method.Vary Method.Vary.Gauge Method.Vary.Gauge.Shot
open scoped FixedMass NNReal InnerProductSpace
local instance transitFixedCascadeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
namespace Reference
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ} 
open Room Shot.Backheat
open scoped ContinuousMap

private theorem scale_cascade {X C ε η H T Z : ℝ} {d : ℕ}
    (h : Envelope m A d K η C ε X) (v : Input) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hH : 0 ≤ H) (hT : 0 ≤ T) (hZ : 0 ≤ Z) :
    (1+rowGain m A d C ε)^n*(Real.exp (-η*A)*(‖kinetic v.2.1‖+Z) +
      t*(X^7*(H+Real.exp (-η*A)*(T+Z)))) ≤
      X^(6*n+7)*(t*H+Real.exp (-η*A)*(‖kinetic v.2.1‖+T+2*Z)) := by
  have hA := zero_le_one.trans h.length
  have hg : 0 ≤ 1+rowGain m A d C ε :=
    add_nonneg zero_le_one (rowGain_nonneg _ _ h.preimage hA)
  have hp : 0 ≤ Real.exp (-η*A)*(‖kinetic v.2.1‖+Z) := by
    positivity
  have hx : 0 ≤ X := by linarith only [h.large]
  rw [pow_add,pow_mul,mul_assoc]
  refine mul_le_mul (pow_le_pow_left₀ hg h.gain n) ?_ (by positivity) (by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hu
    (show 0 ≤ X^7*Real.exp (-η*A)*(T+Z) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right
    (one_le_pow₀ (n := 7) (show 1 ≤ X by linarith only [h.large])) hp
  linarith only [h₁,h₂]


variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < j)
    (z : ℕ → Ω) (v : Input) (V : ℕ → UnitTorusOperator)
local notation "d₀" => h.frozenFace (hi.trans hj)
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)


def fixedCost (x : UnitTorus) (η Z : ℝ) :=
  let T := sandwich (d₀) z v.2.1 (V i)
  let H := Real.sqrt (localEnergy (warm_pos (s.grid.pos (i+1))) T x (24*(A^2*Real.sqrt t₀)))
  t₀*H + Real.exp (-η*A)*(‖kinetic v.2.1‖+‖T‖+2*Z)

/-- The same energy window pays for all recursively reached test centers.
The polynomial degree depends on the number of active steps, not on the mesh. -/
theorem local_cascade {d n k l : ℕ} {η C ε Z b D κ : ℝ}
    {G : KineticMatrix} (hG : matrixCube G (1/8)) (ha : Above h.symbol (matrixHeat G hG))
    (he : 0 ≤ ε) (hb : 0 ≤ b) (hp : FrozenWindow s d n b K η C ε D κ l)
    (hk : j ≤ k) (ht : A*t₁ ≤ t₀) (hD : t₀ ≤ A^d*t₁)
    (hs : Cloud.CompactPast s.grid (fun l => h.frozenMask l z) k n d A)
    (x : UnitTorus) (hv : h.FrozenVacant z x (A^2*Real.sqrt t₀) (t₁/8) i j)
    {Q : ℕ → C(UnitTorus,ℝ)} (hc : Response h (matrixHeat G hG) z v V Q i j)
    (hZ : ∀ l ∈ Finset.Icc i j, ‖V l‖ ≤ Z) :
    ‖vectorRate h (matrixHeat G hG) j z v (V j) x‖ ≤
      (A^(d+2))^(6*n+7) * fixedCost h hj hi z v V x η Z := by
  have h₀ := hZ i (Finset.mem_Icc.mpr ⟨le_rfl,hi.le⟩)
  have hz : 0 ≤ Z := (norm_nonneg _).trans h₀
  let T := sandwich (d₀) z v.2.1 (V i)
  let H := Real.sqrt (localEnergy (warm_pos (s.grid.pos (i+1))) T x (24*(A^2*Real.sqrt t₀)))
  let X := A^(d+2)
  have hx : 0 ≤ X := pow_nonneg s.pos.le _
  have h₁ : 0 ≤ H := Real.sqrt_nonneg _
  let Y := X^7*(H+Real.exp (-η*A)*(‖T‖+Z))
  have h₂ : 0 ≤ Y := by unfold Y; positivity
  have h₃ : 0 ≤ Real.exp (-η*A)*(‖kinetic v.2.1‖+Z) := by
    positivity
  obtain ⟨I,hI,hI',ho⟩ := h.frozen_near hj z x hk hD hs
  refine le_trans ?_ (scale_cascade hp.drift v n (s.grid.pos _).le (s.grid.unit _ hj)
    h₁ (norm_nonneg T) hz)
  refine nested_window h hj hi ht hp.length z x hv hI hI' ho v V hc
    (add_nonneg h₃ (mul_nonneg (s.grid.pos _).le h₂))
    (rowGain_nonneg m d hp.drift.preimage s.pos.le) ?_
  intro r hil hlj htl y R hy hV U hU hM
  have hl := hlj.trans_lt hj
  have h₄ := hZ r (Finset.mem_Icc.mpr ⟨hil.le,hlj⟩)
  have h₅ : ‖V r-V i‖ ≤ 2*Z :=
    (norm_sub_le _ _).trans ((add_le_add h₄ h₀).trans_eq (two_mul _).symm)
  have hτ := s.grid.increasing (Nat.succ_le_succ hlj) hj
  have hG' := single_local h hl hil z v V hG ha hp he hb hU hz (hτ.trans hD) htl h₅ y x hy hV
    hM (hc.charges hil.le hlj)
  have hL : ‖tested h hl z ha v (V r) y‖ ≤ t₀*Y + rowGain m A d C ε * U :=
    hG'.trans (add_le_add (mul_le_mul_of_nonneg_right hτ h₂) le_rfl)
  have hP : Real.exp (-η*A)*(‖kinetic v.2.1‖+‖V r‖) ≤ Real.exp (-η*A)*(‖kinetic v.2.1‖+Z) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl h₄) (Real.exp_pos _).le
  have hE := (norm_add_le (vectorRate h (matrixHeat G hG) r z v (V r) y - tested h hl z ha v (V r) y)
    (tested h hl z ha v (V r) y)).trans (add_le_add
      ((hp.compare h hl hG ha z v (V r) y).trans hP) hL)
  rwa [sub_add_cancel,← add_assoc] at hE


end Reference
end Critical.Shield.Frozen
