import Critical.TransitArcReplayGate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcReplayHistInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Meter.Trace.Growth


open VaryMatrix
open scoped ContinuousMap

namespace Room
variable {s} (h : s.Room (-N,x,0)) {x' : State} (h' : s.Room (-N,x',0)) {n l : ℕ}

local notation "Tape₀" => Critical.Shield.Method.Tape

local notation "τₗ" => s.grid.t (l+1)
local notation "δ₀" => 10*q.setup.δ
local notation "par" => fun x : State => ((-N,x,0) : ℝ × State × State)

theorem desk_evolve (n l : ℕ) (z : Tape₀ n) :
    (h.play n (l+1)).V z = (h.play n l).V z + s.update l (h.deskMask n l z) := by
  let f := m.replay s.grid h.symbol n (⌊N⌋₊:ℝ)
  let d := base h.data.i B h.data.c h.data.kinetic n
  let hn := s.rolling_good.2.1.1
  let b := ((f.flow s.grid hn d).layer d l).start
  let T := Screen.CutHeat.operator (div_pos (s.grid.pos (l+1)) (sq_pos_of_pos hn))
    (Seed.χ_measurable (s.grid.t (l+1))) (Seed.χ_range (s.grid.t (l+1)))
  change _ = b.V z + Screen.correction q.setup.M (s.grid.t (l+1)) T
    (Screen.multiplication (f.m l b z))
  rw [← f.change s.grid hn d l z]
  rfl

variable (hn : n < s.grid.k) (hln : l ≤ n) (z : Tape₀ n)

include hn hln in
theorem desk_update {η : ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hG : ∀ i j, |h.data.G i j - h'.data.G i j| ≤ ε)
    (hk : ε*s.reserve ≤ η)
    (hv : ‖(h.play n l).V z - (h'.play n l).V z‖ ≤ η) :
    ‖s.update l (h.deskMask n l z) - s.update l (h'.deskMask n l z)‖ ≤ amplification m * η := by
  let L := switch_exists.choose
  have hh := switch_exists.choose_spec
  have hl : 0 ≤ L := hh.1.le
  let T := Screen.CutHeat.operator
    (div_pos (s.grid.pos (l+1)) (sq_pos_of_pos s.rolling_good.2.1.1))
    (Seed.χ_measurable τₗ) (Seed.χ_range τₗ)
  have he := (norm_nonneg _).trans hv
  have ht := s.grid.pos (l+1)
  have hM := q.setup.nonneg
  have hf : ‖T‖ ≤ 1 :=
    (Screen.CutHeat.of_radius (div_pos ht (sq_pos_of_pos s.rolling_good.2.1.1))
      (by positivity : 0 < Real.sqrt τₗ/20) (χ_measurable _) (χ_range _) (χ_inner ht)).contract
  have h₁ := multiplication_variation (h.deskMask n l z) (h'.deskMask n l z)
    (mul_nonneg (mul_nonneg (gateRate_nonneg m hl) ht.le) he)
    (desk_mask_matrix h h' hn hln z hl hh.2 hε hG hk hv)
  refine (correction_variation q.setup.M τₗ T (Screen.multiplication (h.deskMask n l z))
    (Screen.multiplication (h'.deskMask n l z))).trans
      ((mul_le_mul ?_ h₁ (norm_nonneg _) (by positivity : 0 ≤ q.setup.M/τₗ)).trans_eq ?_)
  · rw [ContinuousLinearMap.adjoint.norm_map,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hf).trans
      (mul_le_of_le_one_right (by positivity) hf)
  · change q.setup.M/τₗ * (gateRate m L*τₗ*η) = q.setup.M * gateRate m L * η
    field_simp
    ring

include hn in
theorem desk_scaled (hj : l ≤ n+1) {η : ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hG : ∀ i j, |h.data.G i j - h'.data.G i j| ≤ ε)
    (hk : ε*s.reserve ≤ η)
    (hv : ‖(h.play n 0).V z - (h'.play n 0).V z‖ ≤ η) :
    ‖(h.play n l).V z - (h'.play n l).V z‖ ≤ (1+amplification m)^l * η := by
  have hη := (norm_nonneg _).trans hv
  have hA := amplification_nonneg m
  induction l with
  | zero =>
    rw [pow_zero,one_mul]
    exact hv
  | succ k ih =>
    have hh := ih (Nat.le_of_succ_le hj)
    have h₁ : ε*s.reserve ≤ (1+amplification m)^k * η :=
      hk.trans (le_mul_of_one_le_left hη (one_le_pow₀ (le_add_of_nonneg_right hA)))
    have ht := desk_update h h' hn (Nat.le_of_succ_le_succ hj) z hε hG h₁ hh
    rw [h.desk_evolve,h'.desk_evolve,add_sub_add_comm,pow_succ',mul_assoc,add_mul (1:ℝ),one_mul]
    exact (norm_add_le _ _).trans (add_le_add hh ht)

include hn in
theorem desk_exp (hj : l ≤ n+1) {η : ℝ} (hk : dist (par x) (par x')*s.reserve ≤ η)
    (hv : ‖(h.play n 0).V z - (h'.play n 0).V z‖ ≤ η) :
    ‖(h.play n l).V z - (h'.play n l).V z‖ ≤
      Real.exp (historyExponent m*N) * η := by
  refine (desk_scaled h h' hn z hj dist_nonneg (h.matrix_dist h') hk hv).trans
    (mul_le_mul_of_nonneg_right ?_ ((norm_nonneg _).trans hv))
  have hA := amplification_nonneg m
  have he : 1+amplification m ≤ Real.exp (amplification m) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) he _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,historyExponent,mul_assoc,mul_comm (l:ℝ)]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (hj.trans hn)).trans s.grid.count) hA

end Room
end Gauge
end Critical.Shield.Method.Vary
