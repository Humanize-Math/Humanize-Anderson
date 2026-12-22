import PaperAlignment.SecantNatural

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantVelocityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

variable {f : ℝ → State} {σ Q : ℝ} {a : Coordinates.Kinetic}

theorem secant_velocity_price (hn : 1 ≤ N) (hs : 0 < σ)
    (hQ : 1 ≤ Q) (hg : |σ⁻¹*l| ≤ 800/Real.sqrt N) (ha : ‖a‖ ≤ 1) :
    let e := arcDirection f r l (σ • a)
    |2*e.2.1| + ‖e.2.2‖ ≤ 1601*(Q*σ) := by
  have hh := hg.trans (div_le_self (by norm_num) (Real.one_le_sqrt.mpr hn))
  rw [abs_mul,abs_inv,abs_of_pos hs,inv_mul_le_iff₀ hs] at hh
  change |2*l| + ‖σ • a‖ ≤ _
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),norm_smul,Real.norm_of_nonneg hs.le]
  linarith only [hh,mul_le_mul_of_nonneg_left ha hs.le,le_mul_of_one_le_left hs.le hQ]

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem SecantWalk.velocity (hw : v.SecantWalk (f r) (arcDirection f r l (σ • a)) C (Q*σ))
    (hn : 1 ≤ N) (hl : N ≤ L) (hs : 0 < σ) (hQ : 1 ≤ Q)
    (hg : |σ⁻¹*l| ≤ 800/Real.sqrt N) (ha : ‖a‖ ≤ 1)
    (hJ : 4*(2*C+1)*1601*Q < J) :
    cellMassSpeed L N J σ f r ∧
      v.TerminalControl (f r) (arcDirection f r l (σ • a)) (1601*Q*σ) := by
  have hp := secant_velocity_price (f := f) (r := r) hn hs hQ hg ha
  obtain ⟨hb,ht⟩ := hw.bounds (by positivity) hp
  refine ⟨massWeight_speed (zero_lt_one.trans_le hn) hl hs hJ ?_,by rwa [mul_assoc]⟩
  exact hb.trans_eq (by ring)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem secant_size_le (h : Chord.Ends β D₀ L p z) (hu : D₀/L ≤ 1/128)
    (hb : β ≤ 1) (hn : 0 < N) (hm : L ≤ 2*N) (hi : i < k) :
    arcSize N p z k/N ≤ 1 := by
  have hj := h.pos
  have hd : |clock z - clock p| ≤ (1/100:ℝ)*N := by
    have hh := abs_sub_le (clock z/L) 1 (clock p/L)
    rw [abs_sub_comm 1,← sub_div,abs_div,abs_of_pos hj] at hh
    have hu := (div_le_iff₀ hj).mp (hh.trans (add_le_add h.right h.left))
    linarith only [hu,hm,hn,mul_le_mul_of_nonneg_right hb hj.le]
  have hq := (norm_sub_le (kinetic z) (kinetic p)).trans
    (add_le_add (h.last.trans hu) (h.first.trans hu))
  have hk : GridLine.part k ≤ 1 := inv_le_one_of_one_le₀
    (by exact_mod_cast (show 1 ≤ k by omega))
  have hk' : 0 ≤ GridLine.part k := by unfold GridLine.part; positivity
  have he : arcSize N p z k = GridLine.part k * Secant.weight N (clock z-clock p)
      (kinetic z-kinetic p) := by
    rw [arcSize,Secant.weight,Secant.weight,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hk']
    ring
  rw [he,Secant.weight]
  rw [div_le_iff₀ hn,one_mul]
  exact (mul_le_of_le_one_left (by positivity) hk).trans
    (by linarith only [hd,hn,mul_le_mul_of_nonneg_left hq hn.le])


end Gauge
end Critical.Shield.Method.Vary
