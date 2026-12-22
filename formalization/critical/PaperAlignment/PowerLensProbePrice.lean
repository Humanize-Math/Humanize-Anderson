import PaperAlignment.PowerLensVault
import PaperAlignment.EarlierFocusedGrowth
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensProbePriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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





variable {x : UnitTorus} {z z' : ℕ → Ω} {I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))




variable {F c ξ U₀ : ℝ} {d}



variable {X : TangentV} {H η δ S : ℝ} {a : PulseInitial q} {g : ℕ} {e}
variable {σ₁ : ℝ} (hσ₁ : 0 < σ₁) (uσ₁ : σ₁ ≤ 1/100)
theorem lens_probe_price (q : Plan β) (J F : ℝ) (i j : ℕ) :
    JumpPoly fun _ A => 4 * ‖lensFirstTariff hσ₁ uσ₁ q A J F i j‖ + 1 := by
  unfold lensFirstTariff initialCost
  simp only [div_eq_mul_inv,sq]
  repeat' first | exact JumpPoly.const _ | apply JumpPoly.powA | apply JumpPoly.mul |
    apply JumpPoly.add | apply JumpPoly.norm


theorem lens_power_eventually (a : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ A ≥ N, A^a ≤ Real.exp A := by
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a:ℝ) 1 zero_lt_one).eventually
      (ge_mem_nhds (by norm_num : (0:ℝ) < 1)))
  filter_upwards [eventually_ge_atTop T] with N hN A hA
  have hh := hT A (hN.trans hA)
  rw [Real.rpow_natCast,neg_one_mul,Real.exp_neg,←div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),one_mul] at hh
  exact hh

theorem lens_probe_cost {u : ℝ} (hK : 2 ≤ K₀) (hK' : 6*(K₀+2) ≤ historyExponent m)
    (V : Input) (hv : ‖V‖ ≤ H) (hδ : 0 < δ)
    {i : ℕ} (hc : 4*‖S‖+1 ≤ A^i) (he : A^i ≤ Real.exp A) :
    S*shortSize s V*earlierDecayFloor δ (historyExponent m*A)
        (u*Real.exp y/earlierDilation n/Real.exp y) + Real.exp (-(K₀+1)*A)*H ≤
      A^i * Real.exp (-(δ/earlierDilation n*u)) * H + 2 * Real.exp (-(K₀+1)*A) * H := by
  have hH := (norm_nonneg _).trans hv
  have hA := s.pos
  have hd : 0 < earlierDilation n := by unfold earlierDilation;positivity
  have ht := (short_basic s V).trans (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 4))
  have hs : S ≤ ‖S‖ := (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm
  have h : S*shortSize s V ≤ A^i * H := (mul_le_mul hs ht (shortSize_nn s V) (norm_nonneg _)).trans
    (le_trans (le_of_eq (show ‖S‖ * (4*H) = 4 * ‖S‖ * H by ring))
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans hc) hH))
  let T := δ/earlierDilation n*u
  have h₀₀ : A^i * Real.exp (-(min T (historyExponent m*A))) ≤
      A^i * Real.exp (-T) + Real.exp (-(K₀+1)*A) := by
    rcases le_total T (historyExponent m*A) with e | e
    · rw [min_eq_left e];exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [min_eq_right e]
    refine le_trans (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
      (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right hK' hA.le,mul_le_mul_of_nonneg_right hK hA.le,hA])
  unfold earlierDecayFloor
  rw [show δ*(u*Real.exp y/earlierDilation n/Real.exp y) = T by unfold T;field_simp;ring]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le) le_rfl) ?_
  rw [mul_right_comm _ H]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_right h₀₀ hH) le_rfl)
    (le_of_eq (by unfold T;ring))

end Board
end Gauge
end Critical.Shield.Method.Vary
end
