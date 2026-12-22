import Critical.TransitCloudChoice
import Critical.TransitEndPulse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitCloudEarlierInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot
namespace Room
variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < s.grid.k)
    (z : ℕ → Ω) (v : Input) (V U : UnitTorusOperator)
local notation "c₀" => h.faceContact hj
local notation "d₀" => h.faceContact hi
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)

def earlierBudget (C ε : ℝ) :=
  let T := sandwich (d₀) z v.2.1 U
  let F := columnSize (c₀) C
  let L := C+(Shot.price s i j*F+(2/(c₀).S+2/(d₀).S)*F)
  let E := Shot.price s i j * (leak ⌊A⌋₊ * F + t₀ * Real.sqrt (ε/(10*q.setup.δ)))
  ((d₀).base^2 * (Real.sqrt (Shot.energy (div_pos (s.grid.pos (i+1)) (by norm_num : (0:ℝ) < 16)) T)
    * L^2 + ‖T‖ * (E*(2*L+E))) + ‖V-U‖ * F^2)/t₀

theorem earlier_test {C ε R : ℝ} (he : 0 ≤ ε) (x : UnitTorus) (hij : i ≤ j)
    (hv : h.Vacant z x R (t₁/16) i j)
    (hp : ∀ a, Prefilter (div_pos (s.grid.pos (i+1)) (by norm_num : (0:ℝ) < 16))
        C 0 ((m.probes (Real.sqrt t₀)).p a x))
    (hr : ∀ a, Local.Ritz h.symbol (h.layer j z) t₀ ε (testing R x)
        Set.univ ((m.probes (Real.sqrt t₀)).p a x)) :
    ‖h.insertedVector hj z v V x‖ ≤ h.earlierBudget hj hi z v V U C ε := by
  rw [pi_norm_le_iff_of_nonempty]
  intro a
  rw [Real.norm_eq_abs]
  exact h.insert_restart hj hi z v V U
    (div_le_div_of_nonneg_right (s.grid.increasing (Nat.succ_le_succ hij) hj)
      (by norm_num : (0:ℝ) ≤ 16)) le_rfl (hp a)
    (h.prefilter_solution hj z hij hv he (hp a) (hr a))

end Room

/-- Probe constants and localization losses on the entire deterministic list
of admissible earlier levels. No assumptions about later stages enter. -/
theorem earlier_radius (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (d : Alarm.Family m) (B : ℝ) :
    ∃ C K c : ℝ, 0 ≤ C ∧ 0 < K ∧ 0 < c ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w) {j : ℕ} (hj : j < s.grid.k)
      {i : ℕ} (hi : i < j), A*s.grid.t (i+1) ≤ s.grid.t (j+1) →
    ∀ (z : ℕ → Ω) (x : UnitTorus), h.Vacant z x (A^2*Real.sqrt (s.grid.t (j+1)))
      (s.grid.t (i+1)/16) i j → ∀ v V U,
      ‖h.insertedVector hj z v V x‖ ≤ h.earlierBudget hj (hi.trans hj) z v V U C
        (K*Real.exp (-c*A^2)) := by
  obtain ⟨γ,C,hγ,hC,hp⟩ := pulse_preimages d
  obtain ⟨_,K,c,_,hK,hc,hr⟩ := room_ritz W φ m d.profiles B
  refine ⟨C,K,c,hC,hK,hc,?_⟩
  filter_upwards [hr,meshes hp q.setup,eventually_ge_atTop γ⁻¹]
    with A ha hb hg s w h j hj i hi ht z x hv v V U
  have hp := s.grid.pos (j+1)
  have he : s.grid.t (i+1)/16 ≤ γ*Real.sqrt (s.grid.t (j+1))^2 := by
    rw [Real.sq_sqrt hp.le]
    refine (div_le_self (s.grid.pos _).le (by norm_num : (1:ℝ) ≤ 16)).trans ?_
    rw [← inv_mul_le_iff₀ hγ]
    exact (mul_le_mul_of_nonneg_right hg (s.grid.pos _).le).trans ht
  refine h.earlier_test hj (hi.trans hj) z v V U (by positivity) x hi.le hv
    (fun a => hb s.grid j hj _ he a x) ?_
  intro a
  have hu := (ha h hj z x a).2 (A^2*Real.sqrt (s.grid.t (j+1)))
  rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hp).ne'] at hu
  exact hu

end Gauge
end Critical.Shield.Method.Vary
