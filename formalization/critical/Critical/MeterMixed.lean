import Critical.MeterChoice

/-! A mixed difference in physical parameters and observation time
uses only one uniform majorant on each insertion interval. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

open RealAxis.HeatSymbol

private theorem inv_move {H : Hamiltonian} {Q V : UnitTorusOperator}
    {x y : ℝ} (hq : IsDomainInverse (Screen.iso.screened (-x) H) Q)
    (hv : IsDomainInverse (Screen.iso.screened (-y) H) V) :
    Q - V = Q * (Screen.iso.L (-y) - Screen.iso.L (-x)) * V := by
  ext f : 1
  let u : UnitTorusDomain := ⟨V f,hv.inDomain _⟩
  have he : Screen.iso.screened (-y) H u = f := hv.apply_inverse _
  have hh : V f = Q (Screen.iso.screened (-x) H u) := (hq.inverse_apply u).symm
  have hz : f - Screen.iso.screened (-x) H u =
      (Screen.iso.L (-y) - Screen.iso.L (-x)) (V f) := by
    conv_lhs => lhs; rw [← he]
    rw [screened_apply,screened_apply,add_sub_add_left_eq_sub]
    rfl
  change Q f - V f = Q ((Screen.iso.L (-y) - Screen.iso.L (-x)) (V f))
  conv_lhs => rhs; rw [hh]
  rw [← map_sub,hz]

theorem mixed_norm {Q V U T : UnitTorusOperator} {H F : Hamiltonian}
    {x y M D : ℝ}
    (hq : IsDomainInverse (Screen.iso.screened (-x) H) Q)
    (hv : IsDomainInverse (Screen.iso.screened (-y) H) V)
    (hu : IsDomainInverse (Screen.iso.screened (-x) F) U)
    (ht : IsDomainInverse (Screen.iso.screened (-y) F) T)
    (hm : ‖Q‖ ≤ M) (hn : ‖T‖ ≤ M) (hd : ‖Q-U‖ ≤ D) (he : ‖V-T‖ ≤ D) :
    ‖(Q-U)-(V-T)‖ ≤ 2*M*‖Screen.iso.L (-y) - Screen.iso.L (-x)‖*D := by
  let P := Screen.iso.L (-y) - Screen.iso.L (-x)
  have h : (Q-U)-(V-T) = Q*P*(V-T)+(Q-U)*P*T := by
    rw [sub_sub_sub_comm,inv_move hq hv,inv_move hu ht]
    change Q*P*V - U*P*T = _
    rw [mul_sub _ V T,sub_mul Q U P,sub_mul (Q*P) (U*P) T]
    abel
  have hM := (norm_nonneg _).trans hm
  have hD := (norm_nonneg _).trans hd
  rw [h]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hm (norm_nonneg _))) he (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) hn (norm_nonneg _) (by positivity)))).trans_eq ?_)
  change M*‖P‖*D+D*‖P‖*M = 2*M*‖P‖*D
  ring

theorem under {y : ℝ} (hy : y ≤ 0) : time (-y) ≤ 1 := by
  rw [time,neg_neg]
  exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr hy)

variable (s : Gauge W φ m B A)

theorem response_uniform (hj : j ≤ s.grid.k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w u : Input} (h : s.Room w) (g : s.Room u),
    ∃ D : (ℕ → Ω) → ℝ, Integrable D ν₀ ∧ (∫ z, D z ∂ν₀) ≤ C*dist w u ∧
      ∀ z, ∀ {y : ℝ}, y ≤ 0 → ∀ hy : y ∈ s.grid.arc j,
      ‖(h.contact hj hy).fixedG z - (g.contact hj hy).fixedG z‖ ≤ D z := by
  obtain ⟨K,hK,hs⟩ := s.start_change
  let M := q.setup.potential/s.startTime
  have hm : 0 ≤ M := div_nonneg q.setup.bound s.startTime_pos.le
  let T := 1/(β/2)
  have ht : 0 ≤ T := div_nonneg zero_le_one (half_pos q.beta).le
  obtain ⟨C,hC,hc⟩ := m.phase_change W s.grid s.rolling_good.2.1.1 j hm
  let L := T*(8*(1+M*T)+T)*C
  have hl : 0 ≤ L := by
    have := zero_le_one.trans hC
    unfold L
    positivity
  refine ⟨L*K,mul_nonneg hl hK,?_⟩
  intro w u h g
  obtain ⟨D,hi,hd,hv⟩ := hs h g
  refine ⟨fun z => L*D z,hi.const_mul L,?_,?_⟩
  · rw [integral_const_mul,mul_assoc L K]
    exact mul_le_mul_of_nonneg_left hd hl
  intro z y ht' hy
  have h₀ := dist_nonneg.trans (hv z).1
  have h₁ (i k) := (h.matrix_dist g i k).trans (hv z).1
  have h₂ : ‖(h.stage j).V (restore W z) - (g.stage j).V (restore W z)‖ ≤ C*D z :=
    hc (restore W z) h.cube g.cube h.source g.source rfl rfl
      (h.stages hj _) (g.stages hj _) h₀ h₁ (hv z).2
  have ha := (h.contact hj hy).fixed_spec h.near q.short z
  have hb := (g.contact hj hy).fixed_spec g.near q.short z
  change _ ≤ L*D z
  unfold L
  rw [mul_assoc _ C]
  exact VaryMatrix.inverse_compare (d := h.stage j) (e := g.stage j)
    (a := Screen.iso) (b := Screen.iso) (s := -y)
    h.cube g.cube (h.kinetic_stage j) (g.kinetic_stage j)
    (mul_nonneg (zero_le_one.trans hC) h₀)
    (fun i k => (h₁ i k).trans (le_mul_of_one_le_left h₀ hC)) h₂ (g.bounded hj _)
    (.inl rfl) ha.1 hb.1
    (ha.2.trans (div_le_div_of_nonneg_right (under ht') (half_pos q.beta).le))
    (hb.2.trans (div_le_div_of_nonneg_right (under ht') (half_pos q.beta).le))


end Gauge
end Critical.Shield.Method.Vary
