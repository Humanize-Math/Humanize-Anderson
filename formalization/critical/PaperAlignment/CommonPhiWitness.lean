import PaperAlignment.CommonPhiPast

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiWitnessFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

include hj in
theorem bounded_steps (k : ℕ) (hk : j ≤ k) :
    (τ)*‖h.phase j z‖ ≤ (1+q.setup.g)^(k+1)*q.setup.potential := by
  have hv := h.allowed.phiBounded hₐ hj.le z
  change ‖h.phase j z‖ ≤ q.setup.potential / a.startTime at hv
  rw [← show a.grid.t 0 = a.startTime from a.grid.start] at hv
  have hg := q.setup.ratio
  have hr (l : ℕ) (hl : l ≤ a.grid.k) : a.grid.t l ≤ (1+q.setup.g)^l * a.grid.t 0 := by
    induction l with
    | zero => simp
    | succ i ih =>
      refine (a.grid.step i hl).2.trans ?_
      rw [pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hl)) (by positivity)
  refine (mul_le_mul_of_nonneg_left hv (a.grid.pos _).le).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (a.grid.pos _),mul_right_comm _ q.setup.potential]
  refine mul_le_mul_of_nonneg_right ((hr _ hj).trans ?_) q.setup.bound
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (Nat.succ_le_succ hk))
    (a.grid.pos _).le

def energyLimit (q : Plan β) (k : ℕ) :=
  4/3*(6*(4/3*(10*q.setup.δ))+(1+q.setup.g)^(k+1)*q.setup.potential)

include z in
theorem principal_layer (k : ℕ) : Principal (h.stage k).ref := by
  have he : (h.stage k).ref = h.allowed.base.ref := (h.allowed.phi_formula hₐ z k).1
  rw [he]
  exact h.allowed.standard

include hj in
theorem microscopic (i : Fin (a.grid.tiles j).n) (p : Alarm.Ray (h.testWindow j i z) (4/3*(δ₀)))
    (k : ℕ) (hk : j ≤ k) : (τ) * free_energy p.low.u ≤ energyLimit q k :=
  kinetic_bound p (h.stage j) z rfl (h.principal_layer z j) (h.bounded_steps hj z k hk)

theorem witness (i : Fin (a.grid.tiles j).n) (hf : z ∈ h.localFailure j i) :
    ∃ p : Alarm.Ray (h.testWindow j i z) (4/3*(δ₀)),
      unitTorusL2Conjugation p.low.u = p.low.u ∧ Selection.scoreAt (h.testWindow j i z) p.y ≤ 2*m.H := by
  obtain ⟨y,hy,h₀,h₁⟩ := hf
  have hw : 0 < m.width.B*Real.sqrt (τ) := mul_pos
    (lt_of_lt_of_le (by norm_num) m.width.wide) (Real.sqrt_pos.mpr (a.grid.pos _))
  have hd : 0 < (δ₀) := mul_pos (by norm_num) q.setup.pos
  have ht : Screen.rayleigh (α₀) (Screen.form (h.layer j z)) (τ)
      (testing (m.width.B*Real.sqrt (τ)) y) < 6*(δ₀) := h₀
  obtain ⟨p,hp⟩ := real_low (y := y) hw hd (h.reflects z j (a.grid.pos (j+1)))
    (by linarith only [ht,hd])
  exact ⟨⟨y,hy.trans (by change Real.sqrt (τ) ≤ 2*Real.sqrt (τ); linarith only [Real.sqrt_nonneg (τ)]),p⟩,hp,h₁.le⟩

def frame (hj : j < a.grid.k) (i : Fin (a.grid.tiles j).n) (z : Space Ω)
    (p : Alarm.Ray (h.testWindow j i z) (4/3*(δ₀)))
    (hp : unitTorusL2Conjugation p.low.u = p.low.u) :
    Shadow.Frame (δ₀) q.setup.g (energyLimit q) where
  w := h.testWindow j i z
  gap := h.decision_gap hj z
  j := j
  p := p
  real := hp
  microscopic k hk := h.microscopic hj z i p k hk
  earlier := h.earlier hj i z
  phase := a.grid.t j / (τ)
  phase_mem := phase_mem hj
  time := h.past_time hj z i

end PhiPlane
end Critical.Shield.Prescribed
