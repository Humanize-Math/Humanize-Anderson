import PaperAlignment.PowerMicroWindow
import PaperAlignment.PowerMicroPair

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro

open Spatial Board Board.Green
local notation "Pair" => (ℕ → Ω) × (ℕ → Ω)

theorem micro_padding {r : ℝ} (hk : k < s.grid.k)
    (hp : bufferPrice m φ B ≤ A) (hr : ρ ≤ r/A^20) (hu : r^2 ≤ A^28 * s.startTime) :
    ρ + s.buffer ≤ A^2/2*Real.sqrt (s.grid.t k) := by
  have ha := s.pos
  have h₀ : 1 ≤ A := by linarith only [s.large]
  have hτ : s.startTime ≤ s.grid.t k := s.grid.start.symm.le.trans (s.grid.increasing (Nat.zero_le _) hk.le)
  have he : r ≤ A^14*Real.sqrt s.startTime := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,← pow_mul,Real.sq_sqrt s.startTime_pos.le]
    exact hu
  have hg : ρ ≤ Real.sqrt s.startTime := by
    refine hr.trans ((div_le_iff₀' (by positivity)).mpr (he.trans ?_))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₀ (by decide)) (Real.sqrt_nonneg _)
  have hb := buffer_micro s ((Nat.zero_le _).trans_lt hk) hp
  have hv : 1 + A ≤ A^2/2 := by nlinarith only [s.large]
  linarith only [add_le_add hg hb,mul_le_mul hv (Real.sqrt_le_sqrt hτ)
    (Real.sqrt_nonneg _) (by positivity)]

variable [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω]
theorem micro_refresh {x : State} (h : s.Room (-A,x,0)) (hk : k < s.grid.k) (ht : t ∈ s.grid.arc k)
    (hu : t ≤ 0) (hd : 8*m.dependency ≤ A) (hφ : 8*m.d.φ.radius ≤ A)
    (hp : bufferPrice m φ B ≤ A) (hρ : 0 < ρ) (hr : ρ ≤ Real.exp t/A^20)
    (hτ : Real.exp t ^ 2 ≤ A^28*s.startTime) {Q : ℝ} (hQ : 0 < Q) (y : UnitTorus) :
    ∃ E : Set Pair, MeasurableSet E ∧ (Board.insideRefresh W y ρ).real E ≤ Real.exp (-Q*A) ∧
      ∀ᵐ z ∂Board.insideRefresh W y ρ, z ∉ E → h.Quiet k 28 y z.1 → h.Quiet k 28 y z.2 →
        ∀ {D : ℝ}, 1 ≤ D → PowerArc16 (h.contact hk.le ht) z.1 D ratioConst →
        PowerArc16 (h.contact hk.le ht) z.2 D ratioConst →
        ∀ p : UnitTorus × UnitTorus, let b := h.contact hk.le ht
        entrySizeRatio b p (Real.exp t) z.1 ≤ entrySizeRatio b p (Real.exp t) z.2 +
          8 * Real.sqrt (budget φ Q) / A^12 * Real.sqrt (((ratioConst/β)^2+1)*D) := by
  have ha : 1 ≤ A := by linarith only [s.large]
  have he : h.data.i.ε = Real.exp (-A) := by
    change (record h.pos x).i.ε = _
    rw [record_scale]; simp
  have hstart : s.startTime ≤ h.data.i.ε^2 := by
    have hh := micro_sq_le (by norm_num : (0:ℝ) ≤ 2+1) (s.start 0).hb
      (record s.pos (0:State)).i
    rw [record_scale] at hh
    rw [he]
    exact hh
  obtain ⟨E,hE,hcost,hgood⟩ := T_small_gaussian_start W φ 0 ha hQ he y hρ hr hstart hτ
  refine ⟨E,hE,hcost,?_⟩
  have hb := micro_padding hk hp hr hτ
  have ha' : s.grid.t k ≤ A^28*s.startTime :=
    ((h.shot_before hk ht).trans_eq (h.true_arc_time hk.le ht)).trans hτ
  filter_upwards [h.micro_stage hk.le (by simp) hd hφ hb ha' y] with z hz hz' h₁ h₂ D hD h₃ h₄ p
  refine (h.micro_response hk.le ht z.1 z.2 (hz h₁ h₂) p hu hD h₃ h₄).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right ((hgood z hz' _ _).trans ?_) (Real.sqrt_nonneg _)))
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    (pow_nonneg s.pos.le _)
  rw [abs_of_pos h.data.i.coupling_pos]
  exact h.data.size.strength.trans (by linarith only [Real.pi_le_four])

end Critical.Shield.Method.Vary.Gauge.Room
end
