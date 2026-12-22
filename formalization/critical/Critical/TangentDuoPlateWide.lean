import Critical.TangentDuoPlateVacant

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance plateWideFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1050000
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
local instance plateWideSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance plateWideBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)

open Shot
local notation "Z₀" => (ℕ → Ω)
variable {X : Column} {μ : Measure (ℕ → Ω)}

local notation "head₁" => s.grid.firstFace y
local notation "r₁" => A^(θ/2:ℝ)

local notation "η₁" => (1/100000000 : ℝ)
open Tangent.Match

variable {f r d : ℕ} {u₀ χ : ℝ} {E : Set (ℕ → Ω)}

local notation "j₁" => (level) (j+1)
local notation "k₀" => b.panelIndex j i
local notation "trial₁" => s.full_trial
local notation "γ₀" => 2*historyExponent m+60


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem plate_inverse (hi : i+1 < s.grid.k)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2) (hg : A^2 ≤ Real.exp A) :
    1/s.grid.t (i+1) ≤ Real.exp (3*A) := by
  have hh : 0 < 8*(2+1+B+1) := by have := (s.start 0).hb; positivity
  have hA := s.pos
  have he : Real.exp (-A)^2 ≤ Real.exp 2 * (8*(2+1+B+1)) * s.startTime := by
    rw [Gauge.startTime,Seed.micro,record_length,← mul_div_assoc, mul_right_comm (Real.exp 2),
      mul_div_cancel_right₀ _ hh.ne',← Real.exp_add, sq,← Real.exp_add,Real.exp_le_exp]
    linarith only [Nat.floor_le hA.le]
  have hx := he.trans (mul_le_mul hB (s.grid.first _ (Nat.lt_of_succ_lt hi))
    s.startTime_pos.le (sq_nonneg _))
  have h₁ := hx.trans (mul_le_mul_of_nonneg_right hg (s.grid.pos (i+1)).le)
  rw [div_le_iff₀ (s.grid.pos _)]
  have he' := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (2*A)).le
  rw [sq,←Real.exp_add,←mul_assoc,←Real.exp_add,show 2*A+(-A + -A) = 0 by ring,
    Real.exp_zero,←Real.exp_add,show 2*A+A = 3*A by ring] at he'
  exact he'

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem normalized_budget (ha : 0 ≤ a) (hA : 16 ≤ A) (c : ℝ)
    (hk : (s.grid.k:ℝ)+1 ≤ Real.exp (2*A)) :
    ((s.grid.k:ℝ)+1)*(2*Real.exp (c*A)*(Real.exp A*a)) +
      Real.exp (4*A)*(Real.exp (c*A)*(Real.exp A*a)+2*Real.exp (c*A)*(Real.exp A*a)) ≤
      Real.exp ((c+6)*A)*a := by
  have h₁ : Real.exp (2*A) ≤ Real.exp (4*A) := Real.exp_le_exp.mpr (by linarith)
  refine (add_le_add (mul_le_mul_of_nonneg_right (hk.trans h₁) (by positivity)) le_rfl).trans ?_
  have h₂ : 5 ≤ Real.exp A := by linarith only [Real.add_one_le_exp A,hA]
  calc
    _ = 5 * (Real.exp (4*A)*(Real.exp (c*A)*(Real.exp A*a))) := by ring
    _ ≤ Real.exp A * (Real.exp (4*A)*(Real.exp (c*A)*(Real.exp A*a))) :=
      mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = _ := by simp only [← mul_assoc,←Real.exp_add]; ring_nf

/-- One high moment envelope for the entire old trajectory and its
sandwich at the chosen face. Its constants include the inverse time. -/
theorem PanelWide.all_costs (hu : b.PanelWide k X v a (Real.exp A*a) c)
    (hc : 20 ≤ c) (ha : 0 < a) (hv : ‖v‖ ≤ Real.exp (8*A)*a)
    (hA : 16 ≤ A) (hβ : 4/β^2 ≤ Real.exp A)
    (hk : (s.grid.k:ℝ)+1 ≤ Real.exp (2*A)) (hacc : s.Account (Real.exp (2*A)))
    (r : s.Shot y) (ht : 1/(h.contact r.bound r.arc).S ≤ Real.exp (3*A)) :
    ∃ Z : (ℕ → Ω) → ℝ, Bound ν₀ 256 Z (Real.exp ((c+6)*A)) ∧
      ∀ᵐ z ∂ν₀, ‖b.earlierMark k X v a r z‖ ≤ a * Z z ∧
        ‖Trajectory.Body.kinetic v.2.1‖ ≤ a * Z z ∧
        ∀ i ≤ s.grid.k, ‖b.earlierJet k X v a i z‖ ≤ a * Z z := by
  let T := h.contact r.bound r.arc
  let M := Real.exp (c*A)*(Real.exp A*a)
  let F := fun l => b.earlierJet k X v a l
  let Bquant := 2*Real.exp (c*A)*(Real.exp A*a)
  have he (l : Fin (s.grid.k+1)) : Capped ν₀ 256 (F l.val) Bquant :=
    hu.2 _ (Nat.le_of_lt_succ l.isLt)
  unfold Capped at he
  choose Y hY hy using he
  let R z := ∑ i, Y i z
  have hR : Bound ν₀ 256 R (((s.grid.k:ℝ)+1)*Bquant) := by
    simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_succ] using
      (Bound.uniform_sum (T:=Y) (by decide : (256:ℕ) ≠ 0) Finset.univ (fun i _ => hY i))
  obtain ⟨Q,hQ,hq⟩ := hu.2 _ r.bound
  have hM : 0 ≤ M := by unfold M; positivity
  let U z := R z + Real.exp (4*A)*(M+Q z)
  have hU : Bound ν₀ 256 U (Real.exp ((c+6)*A)*a) := by
    have h₁ := (Bound.constant (p:=256) (μ:=ν₀) (x:=M)
      (Real.norm_of_nonneg hM).le).add hQ (by decide)
    have h₂ := h₁.scale (Real.exp (4*A))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at h₂
    exact (hR.add h₂ (by decide)).mono (normalized_budget (s:=s) ha.le hA c hk)
  have hZ := hU.scale a⁻¹
  rw [Real.norm_of_nonneg (inv_nonneg.mpr ha.le),←div_eq_inv_mul,mul_div_cancel_right₀ _ ha.ne'] at hZ
  refine ⟨_,hZ,?_⟩
  have hK : 0 ≤ kineticCost s := kineticCost_nn s
  have hh : kineticCost s ≤ Real.exp (11*A) :=
    (le_add_of_nonneg_right (Real.exp_pos (10*A)).le).trans (by simpa only [show (10:ℝ)+1 = 11 by norm_num] using (bill_price hacc le_rfl))
  have hd : ‖Trajectory.Body.kinetic v.2.1‖ ≤ Real.exp (8*A)*a :=
    ((norm_snd_le v.2.1.2).trans
      ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))).trans hv
  have hK' : kineticCost s * ‖Trajectory.Body.kinetic v.2.1‖ ≤ M := by
    refine (mul_le_mul hh hd (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    unfold M
    rw [←mul_assoc,←mul_assoc (Real.exp (c*A)),←Real.exp_add,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
      linarith only [hA,mul_le_mul_of_nonneg_right hc s.pos.le])) ha.le
  have hτ : 4/β^2/T.S ≤ Real.exp (4*A) := by
    rw [div_eq_mul_one_div]
    refine (mul_le_mul hβ ht (by have := T.positive; positivity) (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add];congr 1;ring
  filter_upwards [ae_all_iff.mpr hy,hq] with z hz hq
  rw [smul_eq_mul,←mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
  have hq₀ := (norm_nonneg _).trans hq
  have hn (i) (_ : i ∈ (Finset.univ : Finset (Fin (s.grid.k+1)))) : 0 ≤ Y i z :=
    (norm_nonneg _).trans (hz i)
  have hr : 0 ≤ R z := Finset.sum_nonneg hn
  have hU₀ : Real.exp (4*A)*(M+Q z) ≤ U z := le_add_of_nonneg_left hr
  have h₁ : M ≤ U z := le_trans (le_add_of_nonneg_right hq₀)
    ((le_mul_of_one_le_left (add_nonneg hM hq₀)
      (Real.one_le_exp_iff.mpr (by linarith only [hA] : 0 ≤ 4*A))).trans hU₀)
  refine ⟨?_,?_,?_⟩
  · have hb := Reading.sandwich_budget T z (h.observation_time r.bound r.arc)
      (h.bounded r.bound (restore W z)) v.2.1 (F (s.grid.firstFace y) z)
    exact hb.trans ((mul_le_mul hτ (add_le_add hK' hq)
      (add_nonneg (mul_nonneg hK (norm_nonneg _)) (norm_nonneg _)) (Real.exp_pos _).le).trans hU₀)
  · exact hd.trans ((mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith only [hA,mul_le_mul_of_nonneg_right hc s.pos.le] :
        8*A ≤ c*A + A)) ha.le).trans (by rw [Real.exp_add,mul_assoc]; exact h₁))
  intro i hi
  exact ((hz ⟨i,Nat.lt_succ_of_le hi⟩).trans (Finset.single_le_sum hn (Finset.mem_univ _))).trans
    (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (add_nonneg hM hq₀)))

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

